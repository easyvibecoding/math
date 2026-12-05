# When low-precision Tiny BERT representations collide

English · [繁體中文](README.zh-TW.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.24854231)

We freeze a pretrained Tiny BERT sentiment model and test every precision on the same 908 UCI sentences. Native pooled states and two fixed PCA representations are separate precision sweeps. The PCA fit, feature scaling, range, heads' training rows, and test cases stay fixed within each sweep. [Illustrated working note](note.pdf)

| Hidden representation | First new opposite-label collision | Mixed codes at onset | Unavoidable errors at onset |
| --- | ---: | ---: | ---: |
| Native 128 dimensions | 1 bit | 2 | 2 |
| Fixed PCA, 4 dimensions | 5 bits | 10 | 10 |
| Fixed PCA, 2 dimensions | 10 bits | 3 | 3 |

The floor is the sum of the minority label count in each exact code group. It rises or stays equal as codes merge. A head using only these codes cannot produce two labels for one code. An oracle using the held-out labels would attain the floor on this set. It serves as an accounting bound while the tested heads train on separate rows. [Formal proof](CollisionFloor.lean)

| Setting | Collision floor | Affine frozen → refit | Gaussian frozen → refit |
| --- | ---: | ---: | ---: |
| Native, 2 bits | 0 | 178 → 172 | 182 → 171 |
| Native, 1 bit | 2 | 181 → 178 | 186 → 178 |
| PCA4, 5 bits | 10 | 179 → 180 | 184 → 181 |
| PCA2, 3 bits | 186 | 186 → 186 | 186 → 186 |
| PCA2, 2 bits | 186 | 186 → 186 | 205 → 186 |

All numbers are errors out of 908. At native two bits, no pair bearing opposite labels shares a full-vector code. Refitting fixes 6 net errors for the affine head and 11 for the Gaussian head relative to their own frozen baselines. On the two-dimensional three-bit representation the two fitted heads reach the floor of 20.48%. Net recovery can increase, disappear or reverse, depending on precision. [Summary JSON](results.json) · [Per-example audit](audit.json) · [Figure](quantization-figure.pdf)

## Experiment design

- **Assets and split.** Tiny BERT `Facececersek/bedrock-sentiment-tiny`, revision `16175109a6e476cee0c388d2aac37429ecf964dd`, with 4,386,178 fixed parameters. Features are the native pooled states before the final linear classifier. The dataset is UCI Sentiment Labelled Sentences, using all 3,000 Amazon, IMDb and Yelp rows. Splits group identical post-truncation token sequences by a fixed salted hash. The resulting 1,528/564/908 split is used for all tracks. No mixed-label token group appears in the test set. The model's own training history follows its card. [Model card](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/blob/main/README.md) · [UCI dataset and license](https://doi.org/10.24432/C57604) · [Dataset paper](https://doi.org/10.1145/2783258.2783380)
- **Precision.** Standardize using the training split only. Each track uses the same fixed range \([-3,3]\) at all precisions and two floating-point controls before and after clipping. Compare against the clipped FP control to isolate rounding. Codes are nested from 16 through 1 bits per coordinate. Only bin midpoints reach the heads, divided by \(\sqrt d\). Precision means bits per coordinate under this scheme, with the other transforms fixed.
- **Readouts.** Both families have the same global score Lipschitz upper bound 6 in normalized Euclidean coordinates, same squared loss, ridge 0.001, and a free intercept. The Gaussian readout adds 48 fixed centers with two bandwidths and budgets the absolute coefficients together with the norm of its affine part. Each refit uses the same training IDs. Frozen heads train once at clipped floating point. Score ties predict the negative label. The original pretrained head is also reported for the native sweep. Model and readout errors in the tables are finite test counts.
- **Witness.** The negative row `amazon:0433` and positive row `amazon:0175` have different token sequences. In the two-dimensional space, eleven-bit codes \((1104,1235)\) and \((1105,1234)\) both become \((552,617)\) at ten bits. `results.json` contains equivalent first-collision examples for all tracks.

## Reproduce

From the repository root with Python 3.12. A new environment may install the pinned requirements. On Linux, the CPU wheel from the PyTorch index can be installed before the remaining requirements. `--fetch` downloads the pinned public ZIP and the already supported Tiny BERT artifacts, then validates their hashes. The cached feature file is local and contains no original text. The reported run used arm64 macOS, CPU FP32 encoding, and deterministic CPU heads with one BLAS thread.

```sh
topic=research/representation-quantization
work=$(mktemp -d)
python3.12 -m venv "$work/venv"
py="$work/venv/bin/python"
"$py" -m pip install -r "$topic/requirements.txt"
"$py" -B "$topic/extract_features.py" --fetch \
  --dataset "$work/sentiment.zip" --model-dir "$work/model" --output "$work/encoded.npz"
"$py" -B "$topic/run_experiment.py" --features "$work/encoded.npz" \
  --output "$work/results.json" --audit "$work/audit.json"
"$py" -B "$topic/check_audit.py" "$work/results.json" "$work/audit.json"
"$py" -B "$topic/plot.py" "$work/results.json" "$work/quantization-figure.pdf"
lake env lean -DwarningAsError=true "$topic/CollisionFloor.lean"
```

To recount the saved test partitions and predictions without loading model weights or extra Python packages, run `python3 -B research/representation-quantization/check_audit.py research/representation-quantization/results.json research/representation-quantization/audit.json`. The verifier checks exact integer counts, nesting, witness codes from recorded hexadecimal coordinates, errors, and paired changes from the saved audit. A full model replay verifies how the coordinates and partitions were generated. Floating-point details can vary across CPU libraries.

## Proof-chain pilot

<!-- claim: QUANT.FLOOR lean -->
<!-- claim: QUANT.COARSEN lean -->
<!-- claim: QUANT.MERGE-EXCESS paper -->
<!-- claim: QUANT.TINY-BERT empirical -->
<!-- claim: BRIDGE.AXIS-THRESHOLD lean-and-exact -->

- `QUANT.FLOOR` and `QUANT.COARSEN` certify the finite label-counting bound and the coarsening inequality in Lean.
- `QUANT.MERGE-EXCESS` gives the exact increase and its strict case in [Theorem 1 of the paper](note.pdf#page=2).
- `QUANT.TINY-BERT` links the fixed experiment to the saved test-set observations and the numerical replay.
- `BRIDGE.AXIS-THRESHOLD` uses the width-two ReLU v2 first-exit lemma in a synthetic network. For input in $[1-r,1+r]$ with $0\le r\le 3/2$, the final first coordinate can reach zero exactly when $r\ge1$. The exact checker excludes zero at $r=99/100$ and verifies $u=0$ at $r=1$. [Width-two ReLU v2](https://doi.org/10.5281/zenodo.24747196) · [Lean proof](SyntheticAxis.lean) · [Rational certificates](synthetic-certificates.json)

[Claim index](../claim-index.json) · [Audit instructions](../claim-index.md)
