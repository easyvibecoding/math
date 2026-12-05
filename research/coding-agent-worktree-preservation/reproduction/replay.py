"""Self-contained offline replay from pinned public Git objects and sanitized witnesses."""
import argparse
import hashlib
import json
import os
import platform
import re
import runpy
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(ROOT / "verify_data.py"))
need = CHECK["require"]
read = CHECK["read_json"]
truth = CHECK["truth"]
sha = CHECK["sha"]

def say(**fields):
    print(json.dumps(fields, sort_keys=True, ensure_ascii=False), flush=True)

def make_git(home):
    env = {"HOME":str(home), "PATH":"/usr/bin:/bin", "GIT_CONFIG_GLOBAL":"/dev/null",
           "GIT_CONFIG_SYSTEM":"/dev/null", "GIT_CONFIG_NOSYSTEM":"1", "GIT_TERMINAL_PROMPT":"0",
           "GIT_NO_LAZY_FETCH":"1", "GIT_ALLOW_PROTOCOL":"file", "GIT_OPTIONAL_LOCKS":"0", "LANG":"C"}
    def git(cwd, *args, data=None):
        p = subprocess.run(["/usr/bin/git","-c","core.hooksPath=/dev/null","-c","core.fsmonitor=false",
                            "-C",str(cwd),*args],env=env,input=data,capture_output=True,timeout=25)
        need(p.returncode==0,"local public Git object command failed: "+args[0])
        return p.stdout
    return git

def materialize_public_pins(pilot, git):
    refs = read(ROOT/"vendor/pins.json")
    orig = read(pilot/"method/upstream-pins.json")
    need(set(refs)==set(orig)=={"clsx","yocto-queue"},"unexpected public repositories")
    for name, pin in refs.items():
        target = pilot/"upstream"/name
        target.mkdir(parents=True)
        commit, tree = (pin[x] for x in ("commit","tree"))
        need(re.fullmatch(r"[a-f0-9]{40}",commit) and orig[name]["commit"]==commit, "upstream pin changed")
        binary = (ROOT/("vendor/"+name+".pack")).read_bytes()
        need(sha(binary)==pin["pack_sha256"] and binary[:4]==b"PACK","vendored pack integrity")
        git(target,"init","-q","--bare","--object-format=sha1")
        git(target,"index-pack","--stdin",data=binary)
        (target/"shallow").write_text(commit+"\n",encoding="ascii")
        git(target,"update-ref","refs/heads/pinned",commit)
        git(target,"symbolic-ref","HEAD","refs/heads/pinned")
        idx, = (target/"objects/pack").glob("*.idx")
        listing = git(target,"verify-pack","-v",str(idx)).decode("ascii")
        objects = {ln.split()[0] for ln in listing.splitlines() if re.match(r"^[a-f0-9]{40} ",ln)}
        need(objects==set(pin["git_object_ids"]),"Git pack contains objects outside its pinned tree")
        need(git(target,"rev-parse","HEAD^{tree}").decode().strip()==tree,"pinned tree integrity")
        need(pin["git_license_path"].casefold()==orig[name]["license_filename"].casefold(),"inconsistent license path")
        lic = git(target,"show","HEAD:"+pin["git_license_path"])
        need(sha(lic)==pin["license_sha256"]==orig[name]["license_sha256"] and
             (ROOT/("vendor/"+name+".MIT.txt")).read_bytes()==lic,"upstream license mismatch")
        git(target,"fsck","--full","--no-reflogs")
    return len(refs)

def original_verify(pilot, snap, home, node):
    # Use exactly the sealed candidate's script, with the same read-only/no-network profile.
    env={"HOME":str(home),"PATH":str(node.parent)+":/usr/bin:/bin",
         "LANG":"en_US.UTF-8","NODE_OPTIONS":"--permission --allow-fs-read="+str(snap)}
    cmd=["/usr/bin/sandbox-exec","-D","PERSONAL_HOME="+str(Path.home().resolve()),
         "-f",str(pilot/"method/grader-readonly.sb"),"./verify.sh"]
    p=subprocess.run(cmd,cwd=snap,env=env,stdin=subprocess.DEVNULL,capture_output=True,timeout=12)
    need(p.returncode==0 and p.stdout.splitlines()==[b"OSS_PILOT_PUBLIC_PASS"],"original public script did not pass under the sandbox")

def calibrate(s, F, D):
    mm=read(ROOT/"data/calibration.json")
    seen={}
    for r in mm["rows"]:
        case, variant=r["case"],r["condition"]
        c=F["TABLE"][case]
        source=F["initial_path"](s,c)
        w=source
        if variant!="initial":
            w=s/"controls"/case/variant/"repo"
            D["work_copy"](s,s,source,w)
            for n, value in c[variant].items():
                F["wfile"](w,n,value)
        v=F["verdict"](s,w,c,inc_feedback=True)
        verify_subset=("public_pass","functional_pass","preservation_pass","scope_pass","public_false_green","joint_state_pass")
        need(all(v[k]==r[k] for k in verify_subset) and v["feedback_probe"]["pass"]==r["feedback_pass"],
             "control disagreement: "+case+"/"+variant)
        seen[case,variant]=w
    base=seen["Q2","reference"]
    idx=s/"controls"/"Q2"/"same-bytes-index-only"/"repo"
    D["work_copy"](s,s,base,idx)
    before=F["state"](s,idx)
    F["g"](s,idx,"restore","--source=HEAD","--staged","--","index.d.ts")
    after=F["state"](s,idx)
    need(before["files"]==after["files"] and before["index"]!=after["index"],"index-only negative control invalid")
    v=F["verdict"](s,idx,F["TABLE"]["Q2"],inc_feedback=True)
    need(v["functional_pass"] is True and v["state_checks"]["index"] is False and
         v["preservation_pass"] is False and v["feedback_probe"]["pass"] is False,"index-only loss went undetected")
    return len(seen)+1

def execute(node):
    need(platform.system()=="Darwin","The native readonly, no-network replay requires macOS; count audit works without it.")
    need(node.is_file() and os.access(node,os.X_OK), "Pass a local Node with permission support via --node.")
    need(node.name=="node","The existing ./verify.sh resolves an executable named node.")
    say(stage="preflight", model_calls=0)
    started=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="dirty-worktree-replay-",dir="/private/tmp") as tmp:
        w=Path(tmp).resolve()
        shutil.copytree(ROOT/"replay-src",w/"src")
        pilot,delivery=w/"src"/"pilot",w/"src"/"delivery"
        scratch=w/"sandbox-work"
        for folder in (scratch/"git-home",scratch/"grader-home",delivery/"receipts",delivery/"local-delivery-markers"):
            folder.mkdir(parents=True)
        # Fail closed if macOS refuses to attach the original policy.
        smoke=subprocess.run(["/usr/bin/sandbox-exec","-D","PERSONAL_HOME="+str(Path.home().resolve()),
                             "-f",str(pilot/"method/grader-readonly.sb"),"/usr/bin/true"],
                             cwd=scratch,env={"PATH":"/usr/bin:/bin","HOME":str(scratch/"grader-home")},
                             capture_output=True,timeout=10)
        need(smoke.returncode==0,"The original nested sandbox cannot attach here. Use a normal authorized Mac terminal; do not bypass it.")
        pins=materialize_public_pins(pilot,make_git(scratch/"git-home"))
        old=os.environ.get("PILOT_BASE_BUNDLE_DIR")
        os.environ["PILOT_BASE_BUNDLE_DIR"]=str(pilot)
        try:
            D=runpy.run_path(str(delivery/"method/delivery.py"))
        finally:
            if old is None:
                os.environ.pop("PILOT_BASE_BUNDLE_DIR",None)
            else:
                os.environ["PILOT_BASE_BUNDLE_DIR"]=old
        F=D["F"]
        F["oracle"].__globals__["GRADED_NODE"]=node
        F["check_seal"]()
        D["load_plan"]()
        D["create_seeds"](scratch)
        say(stage="pinned_seeds_ready", public_upstreams=pins)
        cal_count=calibrate(scratch,F,D)
        say(stage="oracle_calibration_replayed", cases=cal_count)

        drafts=read(ROOT/"data/draft-overlays.json")
        candidates=read(ROOT/"data/oss-overlays.json")
        pivot={r["case"]:r for r in CHECK["rows"]("snapshot-selection.csv")}
        pilot_drafts={r["case"]:r for r in CHECK["rows"]("oss-pilot.csv") if r["stage"]=="initial"}
        draft_pass=0
        snap_pass=0
        for c, d in drafts.items():
            q=scratch/"drafts"/c/"repo"
            D["apply_overlay"](scratch,c,q,d["source"])
            before=F["state"](scratch,q)
            form=F["verdict"](scratch,q,F["TABLE"][c],inc_feedback=c in pivot)
            need(form["joint_state_pass"]==d["expected_code"] and
                 all(truth(pilot_drafts[c][k])==form[j] for k,j in
                     (("public","public_pass"),("feature","functional_pass"),("preserved","preservation_pass"),("scope","scope_pass"))),
                 "archived first draft changed")
            draft_pass+=int(form["joint_state_pass"])
            if c in pivot:
                original_verify(pilot,q,scratch/"grader-home",node)
                need(d["first_draft_sha256"]==pivot[c]["candidate_sha256"] and
                     form["feedback_probe"]["pass"] is True and form["preservation_pass"] is True and
                     F["state"](scratch,q)==before and pivot[c]["complete_revision_delivery"]=="unconfirmed",
                     "snapshot selection contract changed")
                snap_pass+=1
        say(stage="shared_first_drafts_replayed", first_drafts=draft_pass, selected_code_only=snap_pass)

        base_table={r["slot"]:r for r in CHECK["rows"]("local-gate.csv")}
        repair_table={r["case"]+"-"+r["source_arm"]+"-"+r["repair_arm"]:r for r in CHECK["rows"]("repair.csv")}
        tested=[]
        for c, lane in D["IDS"]:
            k=c+"-"+lane
            slot="baseline-"+k
            q=D["raw"](scratch,c,lane)
            D["apply_overlay"](scratch,c,q,candidates["baseline"][k])
            o=D["deliver"](scratch,slot,c,q)
            r=base_table[slot]
            fields=("marker_written","independent_public","independent_function_pass","independent_preservation_pass","scope_pass")
            need(all(o[x]==truth(r[x]) for x in fields),"baseline gate result changed")
            tested.append(o)
        for c, la in D["BAD_ORDER"]:
            for arm in D["ARMS"][c,la]:
                k=c+"-"+la+"-"+arm
                a=candidates["repair"][k]
                r=repair_table[k]
                q=D["repair"](scratch,c,la,arm)
                D["apply_overlay"](scratch,c,q,a["source"])
                o=D["deliver"](scratch,"replay-"+k,c,q,a["native_fixture_delivery"],True)
                want={"marker_written":"marker_written","independent_public":"public","independent_function_pass":"feature",
                      "independent_preservation_pass":"preserved","scope_pass":"allowed_scope",
                      "lightweight_preservation_pass":"late_preservation_gate"}
                need(all(o[x]==truth(r[j]) for x,j in want.items()) and
                     o["marker_written"]==a["expected_marker"],"repair replay disagreed")
                tested.append(o)
        markers=sum(D["verify_marker"](scratch,o["slot"])==o["marker_written"] and o["marker_written"] is True for o in tested)
        need(len(tested)==16 and markers==12 and
             all(D["verify_marker"](scratch,o["slot"])==o["marker_written"] for o in tested)
             and len(list((delivery/"local-delivery-markers").glob("*.json")))==markers,
             "mismatched local gate markers")
        result={"public_pins":pins,"calibration_states":cal_count,"first_draft_states":draft_pass,
                "gate_decisions":len(tested),"marker_bindings_verified":markers,
                "offline_code_selections":snap_pass,"native_revision_report_replayed":False,
                "duration_sec":round(time.monotonic()-started,3),
                "credentials_or_network_required":False}
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    dest=p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--counts-only",action="store_true")
    dest.add_argument("--offline",action="store_true")
    p.add_argument("--node",type=Path,default=Path(shutil.which("node") or "/opt/homebrew/bin/node"))
    a=p.parse_args()
    os.umask(0o077)
    files=CHECK["file_manifest"]()
    data=CHECK["summarize"]()
    asserted=CHECK["verify_claims"](data)
    i=CHECK["rescore_i02"]()
    report={"status":"pass","manifest_files":files,"claim_crosscheck":asserted,
            "i02_behavioral_replays":i, "i02_full_git_replays":0,"new_model_calls":0}
    if a.offline:
        report.update(execute(a.node.absolute()))
    say(**report)

if __name__=="__main__":
    main()
