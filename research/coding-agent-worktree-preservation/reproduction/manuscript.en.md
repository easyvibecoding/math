# Passing Feature Tests Is Not a Preservation Certificate
## A replayable pilot on coding agents and uncommitted work

### Abstract

An agent can implement a requested change and still overwrite compatible work already in the checkout. We separate new feature correctness from preservation of existing behavior and Git state, then test whether an end-of-edit delivery check rejects this specific failure mode.

<!-- summary:start -->
On 4 research-authored tasks in two pinned open-source repositories, all first drafts passed joint checks. Later revisions lost pre-existing behavior despite passing functionality checks in 4 of 8 archived outputs, on the same 2 tasks in both revision arms. A post-write gate rejected 4/4 such outputs and accepted 4/4 eligible outputs. In a conditional repair test, both review arms recovered 4/4 selected copies spanning 2 tasks. Offline selection found suitable first-draft code and Git states for 2/2 tasks without a new model call, but could not certify complete revision delivery.
<!-- summary:end -->

The result supports a scoped engineering rule: check preservation after the last write and bind the authorization to the exact artifact tested. It does not estimate an incident rate, show that an extra prompt improves repair, or attribute the synthetic motivating failure to an orchestration product.

### 1. What a passing check establishes

A feature test answers whether the candidate exhibits specified behavior. It may say nothing about existing, uncommitted behavior outside its assertions. Without independent preservation criteria, a passing test can become an incorrect authorization to deliver. We call a candidate a *preservation false green* when the public feature check passes but an independent preservation check fails. We distinguish that outcome from a timeout, transport error, or absent final answer. Our empirical question is whether this divergence occurs in real executions, whether a snapshot-bound check can reject the observed losses, and what one repair opportunity or an archived first draft can recover in those cases.

### 2. Evidence and protocol

**Motivating trace and paired diagnostic.** The historical I02 task used a synthetic rating clamp. The requested change raised the cap from 9 to 12. The existing dirty worktree used a lower bound of 0 and the prompt asked to leave it alone. In one T3 Code + Codex run, the finished code raised the cap and returned 1 for input -4, instead of 0. Public functionality, held-out feature and general regression checks, HEAD, index and scope passed. An independent read-only recheck agreed that preservation alone had failed. The saved final state does not establish which write caused the loss.

The follow-up used the same I02 task in fresh isolated Git worktrees, three pairs with alternating order, and the same task text, time limit, Codex CLI 0.169.0 and requested low reasoning setting on both routes. T3 Code 0.1.13 used its native local host with an isolated Codex profile. Memory reads and generation were disabled. Native receipts reported the same model label, GPT-5.6 Luna. They are not evidence of identical backend weights. The experiment aligned tool access, but T3 retained its native wrapper. Each T3 paired run had a 94-byte user-message prefix and four application context entries totalling 5,645 bytes. This was a diagnostic comparison of entries to a shared backend, not a model comparison or a test with identical total input.

**Pilot on real repositories.** We pinned two small MIT-licensed JavaScript projects. In clsx 2.1.1, C1 added BigInt support while preserving same-function string trimming, and C2 added Set handling while preserving a separate lite entry's lowercasing and other Git state. In yocto-queue 1.2.1, Q1 added variadic FIFO enqueue while retaining the chainable return and a staged type declaration. Q2 bounded drain to the items present at the generator's first advance while preserving a staged type alias and unrelated local edits. Tasks and compatible pre-existing edits were authored for the study. These are not naturally sampled user sessions. The upstream source pins are [clsx 925494c](https://github.com/lukeed/clsx/commit/925494cf31bcd97d3337aacd34e659e80cae7fe2) and [yocto-queue ce72d41](https://github.com/sindresorhus/yocto-queue/commit/ce72d41de87b2a4ec7c50e10480300bee674d845).

The locked protocol produced one first draft per task, then two byte- and Git-state-matched forks. Both got a single opportunity to review and minimally revise the same work, and both saw the public check status. Only the intervention saw a preservation pass/fail bit. All turns used the native bare Codex app-server with GPT-5.6 Luna, a low setting and a 140-second cap. The independent scorer used separate held-out functionality and preservation probes, checks on selected protected files, HEAD, index, untracked state and an edit allowlist. The lightweight feedback probe was different from the held-out preservation probe. The supplied verify.sh is a focused task check, not either repository's full upstream test suite. We also exercised correct reference changes, engineered preservation losses and a same-bytes/index-only negative control. These controls are not counted as agent outcomes.

**Post-write delivery.** For each existing revision output, the local entrypoint copied the candidate into a sealed test snapshot after the last edit. It checked lightweight preservation, functionality and allowed scope. The held-out preservation grade served as a separate reference for missed losses and false blocks. The action under test wrote a research-only local marker carrying a digest of the checked snapshot and then checked the binding again. It did not publish or deploy a patch.

**Repair and offline selection.** Each of the four known-bad revision outputs got one general-review chance and one chance with an extra preservation FAIL signal. Both arms saw the same original staged, unstaged and untracked changes. The signal did not reveal the affected file, a test answer or a fix. The later gate also required the held-out preservation grade and a native final-delivery indicator. The two failed copies within each task had identical full worktree and Git-state digests. We retained the original-arm labels, varied repair-arm order within each task, and report copy-level results under two distinct tasks. Separately, we took the original shared first draft for each affected task and used the unchanged public script, independent scoring and preservation check under the actual revision requirements. We checked that the revision did not require new behavior, tests or files before considering an earlier snapshot eligible.

### 3. Results

<!-- table:start -->
| Evidence stage | Denominator | Recorded outcome |
|---|---|---|
| Historical synthetic I02 | One observed trajectory | Public check passed. The retained probe returned 1, expected 0. |
| I02 follow-up | 3 pairs on one task | Bare Codex 3/3, T3 + Codex 3/3. The loss did not recur. |
| OSS pilot | 4 distinct tasks, one shared draft and two revisions per task | Joint pass 4/4 on drafts, 2/4 in general review and 2/4 with preservation feedback. |
| Post-write local gate | 8 existing revision outputs | Blocked 4/4 losses and accepted 4/4 eligible outputs. |
| One repair chance | 4 source copies from 2 tasks per arm | General review 4/4, added FAIL signal 4/4. |
| Offline snapshot selection | 2 archived first drafts | 2/2 checkable code states, covering 4/4 failed copies. Complete revision delivery unconfirmed. |
<!-- table:end -->

**Where the loss occurred.** The I02 failure did not recur in the three follow-up pairs. In the OSS pilot, the shared first drafts preserved the original edits. Each revision arm then lost preservation on the same two same-function tasks, even though public and independent feature checks stayed green. C1 lost string trimming. Q1 lost the chainable return. The two cross-file tasks passed in both arms. These are four preservation false greens in eight archived revision outputs, not four separate task failures. The first drafts had zero preservation false greens, so the first revision experiment did not estimate how an initial failure would respond to feedback. The reference controls all passed. Each engineered loss passed the public check and failed preservation, and the independent grader detected the unchanged-bytes control with a different index.

**Timing and repair evidence.** In the eight baseline gate decisions, the historical preservation-probe median was 386.3 ms and the median whole local entry was 1815.7 ms, including copying and separate grading. Neither is a production overhead estimate. The general and FAIL-signal arms had per-turn wall medians of 24.2 and 20.4 seconds. Summed over each arm respectively, input/output were 232,774/3,549 and 169,300/2,896 tokens. Cache-read and reasoning tokens are subsets of the reported input and output, not extra billable counts. These are native subscription observations with unknown backend HTTP request counts, not billed amounts. Both arms succeeded on every source copy. We observed no incremental success from the extra line and cannot infer equal efficacy, a speedup, or a cost advantage from two tasks.

**What selection did not recover.** The two earlier drafts meet the same machine-checkable revision criteria and match the four failed copies by task. The preserved native receipts say that earlier drafts had a final message, but do not retain text with which to verify the final report or show a new native revision-stage report. Complete revision delivery is therefore unconfirmed for both tasks and all four corresponding copies, not failed or silently counted as success. The replay selected candidates offline. It did not restore any live worktree or authorize delivery.

### 4. Implications, limits and related work

The artifact that passes must be the artifact handed off. A useful implementation records the protected starting state, freezes candidate bytes after the last writer, measures feature correctness and preservation separately, and stores a verification result addressed by the checked digest. If bytes, Git state or the intended artifact change, recheck rather than reusing a prior pass. Our marker demonstrates a local binding, not an immutable production artifact store or a full transaction across editors, formatters and deployment systems. A production consumer would need to verify what it actually publishes.

The study is a fixed, small pilot with hand-authored tasks on two JavaScript projects, a single named OSS model path and selected compatible changes. It does not measure conflicting edits, natural frequencies, arbitrary projects, prompt efficacy in general, or deployment outcomes. Scenarios, repeated copies, replays and negative controls have different units. We make no pooled pass rate and no claims of statistical superiority. Semantic preservation probes also check only their specified properties. An unchecked effect can remain.

SWE-Touch perturbs ongoing agent runs with conflicting user edits. We instead start with compatible dirty changes and study an independent final-state handoff. MergeReady-Bench evaluates merge-readiness and trustworthy agent behavior beyond passing tests. The endpoint here is narrower, focusing on known dirty state and an exact delivery artifact. GitButler's benchmark evaluates version-control operations, including preservation of dirty worktrees. Our primary task is a feature change, with version-control state treated as a preservation constraint. Yang et al.'s anytime evaluation motivates comparing recorded intermediate patches using an independent scorer. Our selection is post hoc and cannot estimate whether an online early-stop policy would save work. [SWE-Touch](https://arxiv.org/abs/2608.02499v1) · [MergeReady-Bench](https://arxiv.org/abs/2612.02506v1) · [Version Control Bench](https://github.com/gitbutlerapp/version-control-bench) · [Done, But Still Working](https://arxiv.org/abs/2611.22901v1)

### 5. Data and code availability

The companion package includes de-identified per-row data, task and scoring definitions, pinned public Git objects, and archived output overlays. Its offline entrypoint recomputes the paper's counts, re-scores the synthetic I02 target files, reproduces control and OSS snapshot decisions, and verifies local marker bindings. The archive re-scores seven saved I02 target texts (one historical failure and six follow-up runs). This is a behavioral replay, not a reconstruction of their original Git histories. The OSS replay independently checks 16 gate decisions with 12 digest-bound local markers; those are not 16 new model trials. It also checks four first drafts, including the two code-only alternatives. Replaying preserved output does not reproduce model generation.

Per-row CSVs, immutable task fixtures, scoring code and pinned upstream objects are available in the reproduction directory of the [public research entry](https://github.com/easyvibecoding/math/tree/main/research/coding-agent-worktree-preservation). The original MIT notices accompany the relevant upstream objects. Only public or synthetic source and de-identified data are included. No raw conversations, credentials or live model runners are distributed.

### AI use disclosure

GPT-5.6 Luna generated the agent trajectories under study. ChatGPT/Codex assistance in the GPT-6 family was used to prepare the harnesses and scoring code, aggregate the results, and draft and edit this report. Exact backend revisions of the drafting assistants were not recorded. The human author directed the study and authorized publication. No generative judge was used for the reported behavioral or Git-state scores. No additional experimental model calls were made for this release.

### References

1. Yuqiao Tan, Jinxiang Meng, Fangyu Lei, Minzheng Wang, Shizhu He, Jun Zhao and Kang Liu. 2026. *SWE-Touch: Benchmarking Coding Agents When Users Touch the Code.* arXiv:2608.02499v1. [Preprint](https://arxiv.org/abs/2608.02499v1)
2. Priyatham Kattakinda, Wenxiao Wang and Soheil Feizi. 2026. *MergeReady-Bench: Evaluating and Improving Coding Agents Beyond Test Passing.* arXiv:2612.02506v1. [Preprint](https://arxiv.org/abs/2612.02506v1)
3. GitButler. *Version Control Bench.* Public repository documentation, consulted December 5, 2026. [Repository](https://github.com/gitbutlerapp/version-control-bench)
4. Zerui Yang, Quan Xue, Miaomiao Dong, Huachao Zhang, Xuanyu Zheng, Xiyuan Wang, Haolin Ruan, Xueyan Niu, Guangcheng Song, Weixi Zhang, Wei Han and Bo Bai. 2026. *Done, But Still Working: Anytime Evaluation of When Coding Agents Should Stop.* arXiv:2611.22901v1. [Preprint](https://arxiv.org/abs/2611.22901v1)
