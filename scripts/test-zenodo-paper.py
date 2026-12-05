#!/usr/bin/env python3
"""Exercise the release flow without a Zenodo account or a network."""
import copy
import hashlib
import importlib.util
import unittest
from contextlib import redirect_stderr
from http.client import IncompleteRead
from io import StringIO
from pathlib import Path
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("zenodo_paper", Path(__file__).with_name("zenodo-paper.py"))
release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(release)

MANIFEST = {
    "commit": "3" * 40,
    "pdfs": {"paper.pdf": "research/example/paper.pdf"},
    "metadata": {
        "title": "Example paper", "description": "<p>Example abstract.</p>",
        "version": "v1", "publication_date": "2026-12-05",
        "resource_type": {"id": "publication-preprint"},
        "creators": [{"person_or_org": {"type": "personal", "name": "Example, Author"}}],
        "copyright": "Copyright © 2026 Example Author. All rights reserved.",
        "rights": [],
    },
}
PDFS = {"paper.pdf": b"%PDF-1.7\nExample paper content\n%%EOF\n"}
REVIEW = {"scope": "pdf-only", "verdict": "pass", "pdf_sha256": release.pdf_digests(PDFS),
          "notes": "The independent reviewer checked the main claim on page 1."}
RECORD = "/api/records/101"
DRAFT = RECORD + "/draft"
FILE = DRAFT + "/files/paper.pdf"


def draft_record(paper):
    return {**copy.deepcopy(paper.body), "id": "101", "parent": {"id": "99"},
            "is_published": False}


class ZenodoPaperTests(unittest.TestCase):
    def setUp(self):
        self.paper = release.Paper(copy.deepcopy(MANIFEST))
        self.draft = draft_record(self.paper)
        self.public = {**self.draft, "is_published": True,
                       "pids": {"doi": {"identifier": "10.5281/zenodo.101"}}}
        self.api = unittest.mock.Mock(doi_prefix="10.5281")
        self.api.download.return_value = PDFS["paper.pdf"]

    def entries(self):
        checksum = hashlib.md5(PDFS["paper.pdf"], usedforsecurity=False).hexdigest()
        return {"entries": [{"key": "paper.pdf", "checksum": "md5:" + checksum,
                             "status": "completed"}]}

    def test_stage_only_uploads_explicit_pdf(self):
        self.api.json.side_effect = [
            {"hits": {"hits": []}}, self.draft, {"entries": []}, {}, {}, self.entries(),
        ]
        with redirect_stderr(StringIO()):
            result = release.stage(self.api, self.paper, PDFS, None)
        self.assertEqual(result["draft"], "101")
        self.api.upload.assert_called_once_with(FILE + "/content", PDFS["paper.pdf"])
        self.api.json.assert_any_call(DRAFT + "/files", "POST", files=True, payload=[{"key": "paper.pdf"}])
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_existing_title_version_is_read_back_without_a_new_draft(self):
        self.api.json.side_effect = [{"hits": {"hits": [self.public]}},
                                     self.public, self.entries()]
        result = release.stage(self.api, self.paper, PDFS, None)
        self.assertEqual(result["doi"], "https://doi.org/10.5281/zenodo.101")
        self.api.upload.assert_not_called()
        self.assertNotIn("'POST'", str(self.api.mock_calls))

    def test_prior_version_resumes_an_empty_inherited_draft(self):
        manifest = {**copy.deepcopy(MANIFEST), "previous": "100"}
        manifest["metadata"]["version"] = "v2"
        paper = release.Paper(manifest)
        prior = {**self.public, "id": "100"}
        new_draft = draft_record(paper)
        inherited = copy.deepcopy(new_draft)
        inherited["metadata"].pop("version")
        self.api.json.side_effect = [prior, release.ApiError("GET", RECORD, 404), inherited,
                                     {"entries": []}, new_draft, self.entries(), self.entries()]
        result = release.stage(self.api, paper, PDFS, "101")
        self.assertEqual(result["draft"], "101")
        self.api.json.assert_any_call(DRAFT, "PUT", payload=paper.body)
        self.api.upload.assert_not_called()

    def test_extra_archive_blocks_publication(self):
        extras = self.entries()
        extras["entries"].append({"key": "source.zip"})
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), self.draft, extras]
        with self.assertRaisesRegex(release.ReleaseError, "exactly match"):
            release.publish(self.api, self.paper, "101", PDFS, REVIEW)
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_default_license_blocks_publication(self):
        self.draft["metadata"]["rights"] = [{"id": "cc-by-4.0"}]
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), self.draft]
        with self.assertRaisesRegex(release.ReleaseError, "license differ"):
            release.publish(self.api, self.paper, "101", PDFS, REVIEW)
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_missing_publisher_can_resume_after_confirming_draft_files(self):
        pre_update = copy.deepcopy(self.draft)
        del pre_update["metadata"]["publisher"]
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), pre_update,
                                     self.entries(), self.draft, self.entries()]
        result = release.stage(self.api, self.paper, PDFS, "101")
        self.assertEqual(result["draft"], "101")
        self.api.json.assert_any_call(DRAFT, "PUT", payload=self.paper.body)
        self.api.upload.assert_not_called()

    def test_missing_publisher_blocks_publish_before_action(self):
        del self.draft["metadata"]["publisher"]
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), self.draft]
        with self.assertRaisesRegex(release.ReleaseError, "differs on publisher"):
            release.publish(self.api, self.paper, "101", PDFS, REVIEW)
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_adopts_only_exact_reserved_rights_from_previous_version(self):
        manifest = {**copy.deepcopy(MANIFEST), "previous": "100"}
        manifest["metadata"].update(copyright=None, rights=release.RESERVED_RIGHTS, version="v2")
        paper = release.Paper(manifest)
        draft = draft_record(paper)
        self.assertNotIn("copyright", paper.body["metadata"])
        paper.check_metadata(draft)
        prior_metadata = {**draft["metadata"], "version": "v1", "rights": []}
        prior = {**draft, "id": "100", "is_published": True, "metadata": prior_metadata}
        self.api.json.side_effect = [prior]
        with self.assertRaisesRegex(release.ReleaseError, "prior version.s rights"):
            release.stage(self.api, paper, PDFS, None)
        self.api.upload.assert_not_called()
        self.assertNotIn("'POST'", str(self.api.mock_calls))

    def test_unlabelled_prior_keeps_its_copyright_and_rights_notice(self):
        manifest = {**copy.deepcopy(MANIFEST), "previous": "100"}
        manifest["metadata"].update(
            copyright="Copyright (C) 2026 Example Author. All rights reserved where applicable.",
            rights=release.RESERVED_RIGHTS_WITH_NOTICE, version="v2")
        paper = release.Paper(manifest)
        new_draft = draft_record(paper)
        inherited = copy.deepcopy(new_draft)
        del inherited["metadata"]["version"]
        prior = {**inherited, "id": "100"}
        self.api.json.side_effect = [prior, release.ApiError("GET", RECORD, 404), inherited,
                                     {"entries": []}, new_draft, self.entries(), self.entries()]
        self.assertEqual(release.stage(self.api, paper, PDFS, "101")["draft"], "101")
        self.api.json.assert_any_call(DRAFT, "PUT", payload=paper.body)

    def test_official_supplement_may_be_nested_in_the_same_topic(self):
        pdfs = {**MANIFEST["pdfs"], "supplement.pdf": "research/example/supplement/paper.pdf"}
        paper = release.Paper({**MANIFEST, "pdfs": pdfs})
        self.assertTrue(paper.source.endswith("/research/example"))
        pdfs["supplement.pdf"] = "research/unrelated/paper.pdf"
        with self.assertRaisesRegex(release.ReleaseError, "same research topic"):
            release.Paper({**MANIFEST, "pdfs": pdfs})

    def test_stale_or_blocked_review_cannot_publish(self):
        for receipt in ({**REVIEW, "verdict": "block"}, {**REVIEW, "pdf_sha256": {}},
                        {**REVIEW, "scope": "repo"}, {**REVIEW, "notes": ""}):
            with self.subTest(receipt=receipt):
                self.api.json.side_effect = [release.ApiError("GET", RECORD, 404)]
                with self.assertRaisesRegex(release.ReleaseError, "passing PDF-only review"):
                    release.publish(self.api, self.paper, "101", PDFS, receipt)
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_draft_bytes_checked_even_if_server_checksum_matches(self):
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), self.draft, self.entries()]
        self.api.download.return_value = b"%PDF-1.7\nA different file\n"
        with self.assertRaisesRegex(release.ReleaseError, "readback differs"):
            release.publish(self.api, self.paper, "101", PDFS, REVIEW)
        self.assertNotIn("actions/publish", str(self.api.mock_calls))

    def test_valid_publish_and_retry_read_the_same_public_version(self):
        self.api.json.side_effect = [release.ApiError("GET", RECORD, 404), self.draft,
                                     self.entries(), {}, self.public, self.entries(),
                                     self.public, self.entries()]
        result = release.publish(self.api, self.paper, "101", PDFS, REVIEW)
        self.assertEqual(result["pdf_sha256"], REVIEW["pdf_sha256"])
        self.assertEqual(release.publish(self.api, self.paper, "101", PDFS, REVIEW), result)
        publish_calls = [call for call in self.api.json.call_args_list
                         if call.args[:2] == (DRAFT + "/actions/publish", "POST")]
        self.assertEqual(len(publish_calls), 1)

    def test_manifest_rejects_zip_and_unsafe_paths(self):
        for values in ({"source.zip": "research/example/source.zip"},
                       {"paper.pdf": "research/example/../old.pdf"},
                       {"../paper.pdf": "research/example/paper.pdf"},
                       {"paper.pdf": "/tmp/paper.pdf"}):
            with self.subTest(values=values), self.assertRaises(release.ReleaseError):
                release.Paper({**MANIFEST, "pdfs": values})

    def test_latest_redirect_uses_same_origin_read_only(self):
        handler = release.SameOriginReadRedirects()
        origin = "https://zenodo.org"
        req = release.Request(origin + RECORD + "/versions/latest")
        redirected = handler.redirect_request(req, None, 301, "", {}, origin + RECORD)
        self.assertEqual(redirected.full_url, origin + RECORD)
        for other in ("http://zenodo.org", "https://example.com"):
            self.assertIsNone(handler.redirect_request(req, None, 301, "", {}, other + RECORD))
        write = release.Request(origin + DRAFT, data=b"{}", method="PUT")
        self.assertIsNone(handler.redirect_request(write, None, 307, "", {}, origin + RECORD))

    def test_public_download_uses_no_auth_header(self):
        with patch.object(release, "request") as request:
            release.Zenodo(token="local-test").download(RECORD + "/files/paper.pdf/content", public=True)
            request.assert_called_once_with("https://zenodo.org", RECORD + "/files/paper.pdf/content",
                                            accept="*/*", token=None)

    def test_draft_write_sends_json_and_accepts_rdm(self):
        with patch.object(release, "request", return_value=b"{}") as request:
            api = release.Zenodo(token="local-test")
            api.json(DRAFT, "PUT", payload={})
            request.assert_called_once_with("https://zenodo.org", DRAFT, "PUT",
                                            accept=release.RDM, content_type=release.JSON,
                                            data=b"{}", token="local-test")

    def test_short_read_retries_get_and_never_a_write(self):
        for method, expected_attempts in (("GET", 3), ("PUT", 1)):
            with self.subTest(method=method), patch.object(release, "build_opener") as build:
                reader = build.return_value.open.return_value.__enter__.return_value
                reader.read.side_effect = IncompleteRead(b"partial", 7)
                with self.assertRaisesRegex(release.ReleaseError, "lost its response"):
                    release.request("https://zenodo.org", DRAFT, method)
                self.assertEqual(reader.read.call_count, expected_attempts)

    def test_github_cli_fallback_checks_ancestry_on_the_same_repo(self):
        path = f"repos/{release.REPO}/compare/{self.paper.commit}...main?per_page=1"
        with patch.object(release, "request", side_effect=release.ApiError("GET", path, 403)), \
                patch.object(release.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = ('{"merge_base_commit": {"sha": "%s"}}' % self.paper.commit).encode()
            self.paper.check_main()
            run.assert_called_once_with(["gh", "api", "--hostname", "github.com", path],
                                        capture_output=True, timeout=30, check=False)
            run.return_value.stdout = b'{"merge_base_commit": {"sha": "wrong"}}'
            with self.assertRaisesRegex(release.ReleaseError, "not on public main"):
                self.paper.check_main()


if __name__ == "__main__":
    unittest.main()
