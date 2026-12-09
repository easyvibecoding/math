# Pi math prompting, retry, and tools

[繁體中文完整報告](README.zh-TW.md)

This empirical closeout covers four formal mathematics evaluations and one separate Unicode tool probe. The formal rounds provided **1,052 scorable responses**, including 62 retries from 31 paired first-answer failures, not 1,052 independent questions. Calibration is separate. Pi 1.8.0, low effort, fresh sessions, frozen tasks, and deterministic grading were used.

- Up-front hints did not show a consistent advantage over direct questioning. The two different prompt styles in v2 and v3 were tested on different task sets, so the difference between rounds is not a causal comparison of hint styles.
- In v4, a deterministic external checker triggered a matched retry of the same visible first response. A targeted hint produced no net rescues over plain retry in either model. This is not a model self-diagnosis test and does not establish equivalence.
- On the single tool-probe question, 37 of 42 attempted records were scorable. Three were tool-argument rejections and two remained unconfirmed. With source data provided, Terra scored 3/3 with a calculator and 0/3 without it. Search alone obtained the data without solving the arithmetic. This is a comparison within a shared harness, not between harnesses. The v1 verifier was offered in a later phase, with tool use chosen by the models, and is not a causal estimate of tool use.
- Practical default: ask directly, check externally when possible, retry once after a confirmed error, and select a specialized tool for the actual bottleneck.

[Anonymized outcome rows](outcomes.csv) provide item clusters and outcome labels without prompts, answers or raw sessions. [Provenance](provenance.json) identifies the frozen source versions. [Computed summary](summary.json) contains cell denominators, within-round contrasts, matched retry counts, item-level exploratory intervals and tool-probe outcomes. The public artifacts reproduce the arithmetic from exported labels, not the model calls, source authentication or original grading of private answers. The evidence is empirical, not a theorem or a paper.

From the repository root:

    python3 -B research/pi-math-context/replay.py --check

This uses only the Python standard library. Omit the flag to print the recomputed summary.
