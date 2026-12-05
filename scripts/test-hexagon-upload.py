#!/usr/bin/env python3
"""Test transfer retries and read-back without writing to Hexagon."""

import copy
import importlib.util
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from zipfile import ZipFile

spec = importlib.util.spec_from_file_location(
    "hexagon_upload", Path(__file__).with_name("hexagon-upload.py")
)
client = importlib.util.module_from_spec(spec)
spec.loader.exec_module(client)


class DraftApi:
    route = "/draft-1"
    upload_route = "/draft-1/uploads/upload-1"

    def __init__(self):
        self.upload = None
        self.parts = {}
        self.writes = []
        self.lose_reply = None

    def request(self, path, method="GET", *, payload=None, part=None):
        if method == "GET" and path == self.route:
            return {"id": "draft-1", "status": "uploading",
                    "uploads": [copy.deepcopy(self.upload)] if self.upload else []}
        self.writes.append((method, path, payload))
        if path == self.route + "/uploads" and method == "POST":
            if self.upload:
                raise AssertionError("Reinitialized an existing upload")
            self.upload = {**payload, "id": "upload-1", "status": "uploading",
                           "expectedSizeBytes": payload["sizeBytes"], "sha256": None}
        elif path.startswith(self.upload_route + "/parts/") and method == "PUT":
            number = int(path.rsplit("/", 1)[1])
            if self.parts.setdefault(number, part) != part:
                raise AssertionError("Retried a part with different bytes")
        elif path == self.upload_route + "/complete" and method == "POST":
            content = b"".join(data for _, data in sorted(self.parts.items()))
            if self.upload["expectedSizeBytes"] != len(content):
                raise AssertionError("Completed a partial upload")
            self.upload.update(status="complete", sizeBytes=len(content))
        elif method != "POST" or path not in (self.upload_route + "/expand",
                                                self.upload_route + "/entry-point"):
            raise AssertionError(f"Unexpected API operation {method} {path}")
        if path == self.lose_reply:
            self.lose_reply = None
            raise client.UploadError("Lost the response after the server accepted the request")
        return {}


class UploadTest(unittest.TestCase):
    def setUp(self):
        root = self.enterContext(tempfile.TemporaryDirectory())
        self.state = Path(root) / ".hexagon"
        self.source = Path(root) / "paper.tex"
        self.source.write_bytes(b"123456789")
        self.api = DraftApi()

    def stage(self, path=None, main=None):
        return client.stage_upload(self.api, "draft-1", path or self.source, main, self.state)

    def test_resume_after_an_accepted_part_loses_its_reply(self):
        with patch.object(client, "PART_SIZE", 4):
            self.api.lose_reply = self.api.upload_route + "/parts/2"
            with self.assertRaisesRegex(client.UploadError, "Lost the response"):
                self.stage()
            self.assertEqual(self.api.parts, {1: b"1234", 2: b"5678"})
            receipt = self.stage()
        self.assertEqual(receipt["status"], "complete")
        self.assertEqual(self.api.parts, {1: b"1234", 2: b"5678", 3: b"9"})
        staged = [path for _, path, _ in self.api.writes if path == self.api.route + "/uploads"]
        self.assertEqual(len(staged), 1)

    def test_read_back_after_completion_loses_its_reply(self):
        self.api.lose_reply = self.api.upload_route + "/complete"
        with self.assertRaisesRegex(client.UploadError, "Lost the response"):
            self.stage()
        self.api.writes.clear()
        result = self.stage()
        self.assertEqual(result["sizeBytes"], 9)
        self.assertIsNone(result["serverSha256"])
        self.assertEqual(self.api.writes, [])

    def test_same_size_replacement_is_rejected(self):
        self.stage()
        self.source.write_bytes(b"abcdefghi")
        self.api.writes.clear()
        with self.assertRaisesRegex(client.UploadError, "bytes differ"):
            self.stage()
        self.assertEqual(self.api.writes, [])

    def test_external_upload_without_checksum_is_left_in_place(self):
        self.stage()
        self.state = self.state.parent / "other-checkout"
        self.api.writes.clear()
        with self.assertRaisesRegex(client.UploadError, "without a local checkpoint"):
            self.stage()
        self.assertEqual(self.api.writes, [])

    def test_zip_expands_and_selects_its_main_tex(self):
        source_zip = self.source.with_suffix(".zip")
        with ZipFile(source_zip, "w") as archive:
            archive.writestr("tex/paper.tex", self.source.read_bytes())
        self.stage(source_zip, "tex/paper.tex")
        self.assertEqual(self.api.upload["kind"], "source-archive")
        self.assertEqual(self.api.writes[-2:], [
            ("POST", self.api.upload_route + "/expand", None),
            ("POST", self.api.upload_route + "/entry-point", {"relativePath": "tex/paper.tex"}),
        ])

    def test_transport_supplies_bearer_on_stdin_and_part_from_private_file(self):
        fake_token = "test-credential"

        def run_curl(command, *, input, **kwargs):
            self.assertEqual(command[:2], ["curl", "-q"])
            self.assertNotIn("--location", command)
            self.assertFalse(any(fake_token in arg for arg in command))
            self.assertIn(b"Authorization: Bearer test-credential\n", input)
            file_argument = command[command.index("--data-binary") + 1]
            self.assertTrue(file_argument.startswith("@"))
            self.assertEqual(Path(file_argument[1:]).read_bytes(), b"exact part bytes")
            self.assertEqual(Path(file_argument[1:]).stat().st_mode & 0o777, 0o600)
            return subprocess.CompletedProcess(command, 0, b'{"ok":true}\n200', b'')

        api = client.Hexagon(fake_token)
        with patch.object(client.subprocess, "run", side_effect=run_curl):
            result = api.request("/draft-1/uploads/upload-1/parts/1", "PUT",
                                 part=b"exact part bytes", read_result=True)
        self.assertEqual(result, {"ok": True})


if __name__ == "__main__":
    unittest.main()
