# Passing Feature Tests Is Not a Preservation Certificate

English · [繁體中文](README.zh-TW.md)

A small experimental paper about coding agents and uncommitted work. A feature check can pass even when a compatible pre-existing change has been overwritten. In this pilot, a post-write, snapshot-bound check blocked all four observed bad outputs and accepted all four eligible outputs. The bad outputs were copies from two distinct tasks. The conditional repair arms each passed 4/4. This is not a product ranking or an estimate of general failure rates.

[Paper (PDF)](paper.pdf) · [Manuscript](reproduction/manuscript.en.md) · [Per-row data](reproduction/data/) · [Offline replay](reproduction/README.md) · [References and upstream licenses](reproduction/REFERENCES.md)

For portable count and manuscript checks, run from this directory:

    cd reproduction
    python3 -I -B replay.py --counts-only

For the original full Mac replay (no model, credentials, fetch or package installation), see [the replay instructions](reproduction/README.md). The seven I02 results are archived behavior checks. The 16 OSS delivery decisions use archived snapshots, not new model runs.

The PDF can be rebuilt from the repository root with XeLaTeX:

    bash scripts/build-papers.sh /tmp/math-paper-preview research/coding-agent-worktree-preservation/paper.tex

The original upstream objects retain their MIT notices. The report is an empirical result, not a formal proof.
