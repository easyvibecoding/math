# Hexagon API source uploads

Use [hexagon-upload.py](../scripts/hexagon-upload.py) to stage a standalone TeX
file or TeX ZIP on a private draft using Python 3 and curl. Prepare a package
from the fixed GitHub commit and check the public record and account draft
list for that version before creating a draft. The tool supports creation,
uploading, and status read-back. Final submission follows the project’s approval process.
[Research instructions](../AGENTS.md) · [Hexagon API specification](https://hexagonmath.org/api/v1/openapi.json)

## Credential setup

Use a personal `submissions:write` credential issued in Hexagon’s account
settings after signing in again with ORCID. Each credential is scoped to the
drafts it creates and uses the account’s ordinary submission allowance. Resume
existing browser drafts through the account that created them.
[Hexagon account](https://hexagonmath.org/account) · [API permissions](https://hexagonmath.org/api/v1/openapi.json)

On macOS, store the credential in Keychain through the hidden password prompt.

```sh
/usr/bin/security add-generic-password -a math-publisher -s easyvibecoding.math.hexagon -U -w
```

A secret manager can also inject `HEXAGON_SUBMISSION_TOKEN` into the script’s
environment. Keep credentials in Keychain or the secret manager. `.gitignore`
covers `.env.hexagon`, `.hexagon-token`, `hexagon-token.txt`, and the `.hexagon/`
directory for local draft metadata and checksums.

## Stage one reviewed package

1. Save the exact, approved paper metadata in `.hexagon/paper.json` using the
   API’s `SubmissionMetadata` schema. Provide the approved title, abstract,
   author names and ORCID, subject, MSC classification, AI declarations,
   license, and the applicable confirmations. The `authors` objects use
   `name`, `orcid`, and `affiliation`. A privately staged draft can set
   `rightsConfirmed` to `false` until the author confirms the deposit terms.
   Use the `comments` field for the version DOI and fixed GitHub link.
   [Metadata schema](https://hexagonmath.org/api/v1/openapi.json)
2. For a new work with no matching draft or record, choose a stable idempotency
   key for that paper and version. Record the returned draft ID locally. A
   repeated key with the same metadata can resume the same draft within the
   API’s documented 24-hour window. For later commands, use the saved draft ID
   as `DRAFT_ID`.

   ```sh
   python3 -B scripts/hexagon-upload.py create .hexagon/paper.json --idempotency-key PAPER-VERSION-KEY
   ```

3. Stage the ZIP, supplying the path to its main file. For a standalone TeX
   file, supply `paper.tex` in place of `paper.zip` and omit `--main`.

   ```sh
   python3 -B scripts/hexagon-upload.py upload DRAFT_ID paper.zip --main paper.tex
   python3 -B scripts/hexagon-upload.py status DRAFT_ID
   python3 -B scripts/hexagon-upload.py status DRAFT_ID --preview
   ```

   The upload command resends identical numbered parts after interruptions,
   verifies the server’s `complete` status and byte count, and checks the remote
   SHA-256 when the API provides it. Preserve the ignored `.hexagon/uploads/`
   checkpoints alongside the local package to resume interrupted transfers.
   For a ZIP, the tool also requests expansion and main-file selection. Hexagon
   runs its compiler after upload through the preview and submission workflow.

Run the offline retry checks with `python3 -B scripts/test-hexagon-upload.py`.
