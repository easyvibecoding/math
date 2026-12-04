"""Read pinned public Git objects and run one upstream test in a sealed temporary tree."""

from hashlib import sha256
from importlib.metadata import distribution
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
from time import perf_counter_ns


HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / "workflow.lock.json").read_text(encoding="utf-8"))


def wire(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def digest(value):
    return sha256(value).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def durable_json(path, value):
    scratch = path.with_suffix(".new")
    with scratch.open("wb") as handle:
        handle.write(wire(value) + b"\n")
        handle.flush()
        os.fsync(handle.fileno())
    scratch.replace(path)


def git(repo, *args):
    return subprocess.check_output(["git", "--git-dir", str(repo), *args], timeout=15)


def prepare(repo, temp):
    commit = LOCK["git_commit"]
    parent = LOCK["parent"]
    if git(repo, "rev-parse", f"{commit}^").decode().strip() != parent:
        raise ValueError("local objects must match the public parent and successor")
    archive = git(repo, "archive", "--format=tar", commit)
    previous = git(repo, "show", f"{parent}:{LOCK['source_path']}")
    inputs = {}
    for key in ("fixed", "parent-cli-overlay"):
        root = temp / key
        root.mkdir()
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            if any(not (m.isfile() or m.isdir()) for m in tar):
                raise ValueError("this sample uses regular archived files only")
            tar.extractall(root, filter="data")
        if key != "fixed":
            (root / LOCK["source_path"]).write_bytes(previous)
        for path in sorted(root.rglob("*"), key=lambda x: -len(x.parts)):
            path.chmod(stat.S_IMODE(path.stat().st_mode) & ~0o222)
        root.chmod(stat.S_IMODE(root.stat().st_mode) & ~0o222)
        inputs[key] = root
    return inputs


def tree(root):
    records = {}
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError("symlink outside this snapshot contract")
        if path.is_file():
            mode = "executable" if path.stat().st_mode & 0o111 else "ordinary"
            records[path.relative_to(root).as_posix()] = [mode, digest(path.read_bytes())]
        elif not path.is_dir():
            raise ValueError("non-regular dependency in the snapshot")
    return records


def runtime():
    if sys.version.split()[0] != LOCK["python"]:
        raise ValueError(f"run with the already installed Python {LOCK['python']}")
    packages = {}
    for name, version in sorted(LOCK["distributions"].items()):
        found = distribution(name)
        if found.version != version:
            raise ValueError(f"{name} {found.version} differs from pinned {version}")
        files = []
        for rel in sorted(found.files or ()):
            if ".." in rel.parts or rel.is_absolute():
                continue
            if rel.suffix not in {".py", ".so", ".dylib"} and rel.name != "METADATA":
                continue
            path = found.locate_file(rel)
            files.append([str(rel), digest(path.read_bytes())])
        if not files:
            raise ValueError(f"no package files to verify for {name}")
        packages[name] = {"version": version, "fingerprint": digest(wire(files)), "files": len(files)}
    return {"python": LOCK["python"], "python_binary": digest(Path(sys.executable).read_bytes()),
            "packages": packages, "runner": digest(Path(__file__).read_bytes())}


def subject(root, runtime_id):
    start = perf_counter_ns()
    manifest = tree(root)
    fields = dict(scope=LOCK["scope"], version=LOCK["decision_version"], git=LOCK["git_commit"],
                  tree=digest(wire(manifest)), runtime=digest(wire(runtime_id)), test=LOCK["test_node"])
    isolation = dict(files=len(manifest), digest=fields["tree"], cli=manifest[LOCK["source_path"]][1],
                     test_file=manifest["tests/test_cli.py"][1])
    return fields, isolation, perf_counter_ns() - start


TEST_DRIVER = """
from pathlib import Path
import sys
import flask
import pytest

expected = Path('src/flask/__init__.py').resolve()
assert Path(flask.__file__).resolve() == expected, flask.__file__
print('Verified import: src/flask/__init__.py', flush=True)
raise SystemExit(pytest.main(['-p', 'no:cacheprovider', '-q', sys.argv[1]]))
"""


def diagnose(root, workspace, selected):
    env = {
        "PATH": os.defpath, "PYTHONPATH": str(root / "src"), "PYTHONDONTWRITEBYTECODE": "1",
        "PYTEST_DISABLE_PLUGIN_AUTOLOAD": "1", "PYTHONHASHSEED": "0", "LC_ALL": "C",
        "TZ": "UTC", "TMPDIR": str(workspace),
    }
    before = perf_counter_ns()
    try:
        run = subprocess.run([sys.executable, "-B", "-c", TEST_DRIVER, LOCK["test_node"]],
                             cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, timeout=20)
        elapsed = perf_counter_ns() - before
    except subprocess.TimeoutExpired as exc:
        text = exc.stdout.decode(errors="replace") if isinstance(exc.stdout, bytes) else exc.stdout or ""
        return receipt(selected, "unknown", -1, text.replace(str(root), "$SNAPSHOT")), perf_counter_ns() - before
    text = run.stdout.replace(str(root), "$SNAPSHOT").replace(str(workspace), "$TMP")
    passed = run.returncode == 0 and re.search(r"^1 passed\b", text, re.MULTILINE)
    failed = run.returncode == 1 and "1 failed" in text and "FAILED tests/test_cli.py::test_load_dotenv" in text
    verdict = "pass" if passed else "fail" if failed else "unknown"
    return receipt(selected, verdict, run.returncode, text), elapsed


def receipt(selected, verdict, exit_code, output):
    return dict(kind="trusted-local-runner-v1", subject=selected, verdict=verdict,
                exit_code=exit_code, stdout=output, stdout_sha256=digest(output.encode()))


def usable(record, selected):
    if record is None:
        return False, "missing"
    if record.get("kind") != "trusted-local-runner-v1" or record.get("subject") != selected:
        return False, "dependency-or-scope-mismatch"
    stdout = record.get("stdout")
    if not isinstance(stdout, str) or digest(stdout.encode()) != record.get("stdout_sha256"):
        return False, "bad-stdout-digest"
    passed = record.get("exit_code") == 0 and re.search(r"^1 passed\b", stdout, re.MULTILINE)
    failed = record.get("exit_code") == 1 and "1 failed" in stdout and "FAILED " + LOCK["test_node"] in stdout
    if (record.get("verdict") == "pass" and passed) or (record.get("verdict") == "fail" and failed):
        return True, "bound"
    return False, "no-verifiable-test-outcome"
