# Zenodo PDF releases

This workflow publishes separately citable preprints and working papers from a
fixed commit of [easyvibecoding/math](https://github.com/easyvibecoding/math).
One deposit contains the paper PDF and any official supplement PDFs for the
same work. GitHub carries the TeX, Lean proofs, replay code and data.

## One-time setup

1. In [Zenodo Applications](https://zenodo.org/account/settings/applications/),
   create a personal access token with the deposit write and actions scopes.
   Use the existing account that owns the papers.
2. On macOS, enter the token into the hidden prompts in Terminal, with
   the password flag last.

   ~~~sh
   /usr/bin/security add-generic-password -a math-publisher -s easyvibecoding.math.zenodo -U -w
   ~~~

   On another system, inject the token into the process as
   **ZENODO_ACCESS_TOKEN** from its secret manager. Keychain and environment
   are the supported sources. Keep tokens out of commands, files in the
   checkout, chat, and logs. The browser is used for the initial account
   action.
3. Check account access. The example selects an existing public paper from
   the account's own records. This does a read-only request.

   ~~~sh
   python3 -B scripts/zenodo-paper.py auth --owned-record 24851095
   ~~~

Use a separate [Zenodo sandbox](https://sandbox.zenodo.org/) account and
credential for integration experiments. Add **--sandbox** before the
subcommand and inject **ZENODO_SANDBOX_ACCESS_TOKEN** or use the Keychain
service **easyvibecoding.math.zenodo.sandbox**. Sandbox DOIs are for testing.

## Release one reviewed paper

1. Use the [drafting checks](../AGENTS.md#起稿與早期核對) when preparing the
   central claim, proof, and evidence. From the exact candidate PDF, obtain
   an [independent PDF-only review](../AGENTS.md#公開前的-pdf-獨立審閱).
   Save its verdict, page-specific notes, and the SHA-256 of each file.
   Follow the technical checks and verify the resulting commit is on
   public **main**.
   If GitHub rate-limits the public ancestry check, the tool can repeat
   that read with an existing **gh** login for **github.com**.
2. In a local **.zenodo/** folder, create a manifest whose author, date,
   version, abstract, and copyright match the approved paper. The files map
   each Zenodo filename to a path in one research topic, including an
   official supplement in a subdirectory of that topic. Replace the
   placeholders below before use.

   ~~~json
   {
     "commit": "<full commit SHA on public main>",
     "pdfs": {"paper.pdf": "research/topic/paper.pdf"},
     "metadata": {
       "title": "<paper title>",
       "description": "<p>Approved public abstract.</p>",
       "version": "v1",
       "publication_date": "2026-12-05",
       "resource_type": {"id": "publication-preprint"},
       "creators": [{
         "person_or_org": {
           "type": "personal",
           "family_name": "Hsu",
           "given_name": "Chia Chuan",
           "name": "Hsu, Chia Chuan"
         }
       }],
       "copyright": "Copyright © 2026 Chia Chuan Hsu. All rights reserved.",
       "rights": []
     }
   }
   ~~~

   For an authorized new version of an existing paper, add **previous** with
   the latest version's numeric Zenodo ID and use the new version label.
   Reuse the approved rights of the series. For the earlier custom rights
   label, set **copyright** to JSON null and **rights** to
   **[{"title":{"en":"All rights reserved where applicable"}}]**. The tool
   checks this against the earlier version. If the earlier record also
   has a copyright field or the existing English copyright notice inside
   the custom rights label, keep those exact values. An earlier record
   without a version label can still be used as a version parent.
   It uses [the
   InvenioRDM API](https://inveniordm.docs.cern.ch/reference/rest_api_drafts_records/)
   and checks the actual rights and copyright returned by Zenodo. The
   legacy deposit API can apply a default license, so use the RDM record
   endpoints for this rights configuration. The tool supplies and checks
   `Zenodo` in the publisher field required for DOI registration.

   Store the independent result in **.zenodo/review.json**. Use the
   actual reviewed file's digest and reviewer notes. The same paper can
   have multiple entries if the reviewer received its official supplements.

   ~~~json
   {
     "scope": "pdf-only",
     "verdict": "pass",
     "pdf_sha256": {"paper.pdf": "<sha256 of the reviewed PDF>"},
     "notes": "<review verdict, page-level findings or linked review receipt>"
   }
   ~~~

3. Check the account for the same work, including any older title. Stage
   the release. The tool gets its PDFs from the public pinned commit. It
   saves a draft and reports its ID, or verifies the already published
   same-title/version record. To continue a known draft, pass its ID with
   **--draft**. For a source file or rights mismatch, inspect the selected
   draft before editing.

   ~~~sh
   python3 -B scripts/zenodo-paper.py stage .zenodo/paper.json
   ~~~

4. Use the returned draft ID in place of **DRAFT_ID**. Publishing requires
   the review digest and checks the remote draft's metadata, rights, complete
   file list and actual PDF bytes before sending the publish action. Work
   on one draft at a time and keep the form closed while publishing through
   the CLI. A lost response calls for inspecting that same ID, or checking
   My uploads after interrupted draft creation, before retrying.

   ~~~sh
   python3 -B scripts/zenodo-paper.py publish .zenodo/paper.json DRAFT_ID --review .zenodo/review.json
   ~~~

5. The publish command reads back the public version and reports the version
   DOI, Git commit, and file digests. The following command repeats that
   comparison without a token. Open the resulting DOI and update the
   English and Traditional Chinese indexes.

   ~~~sh
   python3 -B scripts/zenodo-paper.py verify .zenodo/paper.json RECORD_ID
   ~~~

The uploader stops on extra files or a same-name file with different bytes.
For an old ZIP-containing release, create a new version and upload only the
fixed PDF files. Zenodo's automatic GitHub integration archives source files,
so use it for software archives only when that format is intended.

Run the offline tests with **python3 -B scripts/test-zenodo-paper.py**.
