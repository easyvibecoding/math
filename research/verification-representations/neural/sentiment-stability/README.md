# Text classification stability checker

English · [繁體中文](README.zh-TW.md) · [Raw results](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736147)

Enter an English movie review, pick positions, and list the edits the model should check. The local CLI reports the original class and the winning logit minus the other logit. It shows either complete stability over the listed choices, a flip with the fewest changed positions, or how much it covered before the budget ran out.

## Run it

From the math repository root with Python 3.12, install the dependencies and fetch the model once. On Ubuntu 24.04 or Windows WSL 2, install PyTorch from its CPU index before installing the rest. On macOS the requirements command installs the corresponding wheel. The download command uses system curl. [PyTorch installation instructions](https://pytorch.org/get-started/locally/)

~~~bash
topic=research/verification-representations/neural/sentiment-stability
python3.12 -m venv .venv/sentiment-stability
. .venv/sentiment-stability/bin/activate
if [ "$(uname -s)" = Linux ]; then
  python -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.7.1
fi
python -m pip install -r "$topic/requirements.txt"
python -B "$topic/check.py" --fetch-model
python -B "$topic/check.py"
~~~

The app saves four SHA-256-checked files under the topic's ignored `.model` directory. The bundle uses Tiny BERT trained on a subset of the English SST-2 reviews, with 4,386,178 parameters and revision `16175109a6e476cee0c388d2aac37429ecf964dd`. Queries run locally with the pinned tokenizer, single-thread CPU FP32, eager attention, and a fixed 8-by-64 padded input shape. The winning label is the larger logit, with ties assigned to NEGATIVE. The app rejects inputs over 64 tokens including BERT's special tokens. [Pinned model card](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/tree/16175109a6e476cee0c388d2aac37429ecf964dd)

The pinned fine-tuned model card lists MIT. It credits the PyTorch conversion of Google's small BERT checkpoint. Google's original release lists Apache-2.0, and the SST-2 dataset card marks its license as unknown. This repository provides the checker and synthetic fixtures. Model files are fetched from their source into a local cache. [Pinned fine-tune](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/commit/16175109a6e476cee0c388d2aac37429ecf964dd) · [Google checkpoint](https://huggingface.co/google/bert_uncased_L-2_H-128_A-2) · [SST-2](https://huggingface.co/datasets/stanfordnlp/sst2)

## Three demos

| Menu | Command option | Result |
|---|---|---|
| 1 | `--demo stable` | All 27 assignments stay positive. The smallest winning margin is 3.915850. |
| 2 | `--demo flip` | “The movie was good and fun.” becomes “The movie was uneven and slow.” The original and both single edits stay positive, so two replacements are necessary. |
| 3 | `--demo unknown` | The same flip query with one allowed inference beyond the original covers two of four assignments and returns unknown. |

Menu 4 accepts a custom query. Positions count whitespace-separated chunks of the original, so punctuation attached to a word belongs to that position. Enter one line per position such as `4=uneven|dull`. End the list with a blank line. Each position may keep its original text even when replacement options are given. The app counts Cartesian-product assignments, and ignores repeated identical choices at a position. A change counts as one changed position even if the replacement has multiple words. Coverage refers to the literal user-supplied options.

For scripted use, save a JSON object and pass `--case path/to/case.json --json`. Put all choices for a position in one array. An item may contain punctuation, spaces, or the empty string. Duplicate JSON keys are rejected. Pass `--budget all` to remove the prediction cap. Search can stop once it finds a minimum flip. Pass `--method exhaustive` to disable case merging. The default budget is 128 model representatives beyond the original. The original logits, allowed edits, coverage, and any minimum witness are machine-readable.

~~~json
{
  "sentence": "The movie was good and fun.",
  "replacements": {"4": ["uneven"], "6": ["slow."]}
}
~~~

## Search and coverage

The reference checker visits assignments in increasing number of changed positions. Once it finds a flip at distance $d$, it has checked the original and every assignment with fewer than $d$ changed positions. With no flip, it reports stability only after every assignment is covered. A finite budget may produce unknown. The JSON field for coverage includes the original.

The tested transfer from the coupled-attention work is to preserve exact dependence before evaluating the model. For printable ASCII with square brackets excluded, the pinned BERT tokenizer lowercases the entire text and no registered special token can be extracted from the raw text. Choices with the same lowercase text at a position therefore induce identical token IDs, positions and masks in every context within this domain. The tokenizer projection has an exact equality certificate for these classes. For each product of classes, the checker keeps the original choice where available and otherwise takes the first permitted replacement. The product of class sizes gives the number of assignments covered, and the representative minimizes the number of edited positions in its class. The same distance-ordered search proves minimum flips after this reduction. A query outside the tested alphabet, or one with no case classes to merge, takes the exhaustive path. [Tokenizer normalizers](https://huggingface.co/docs/tokenizers/api/normalizers)

All app runs place a token sequence into a deterministic slot in the fixed-shape batch. The BERT forward operations keep examples separate across the batch axis. Using a fixed slot and shape keeps batching arithmetic consistent when a representative takes the place of many assignments. The six comparisons also include an ordinary packed baseline with the same fixed batch shape, which agreed on the recorded decisions. The previous analytic attention bound concerns a different computation, and the prototype's only reusable shortcuts come from identical tokenizer inputs. Related verification work studies richer substitution domains using interval propagation. [Coupled attention](../coupled-attention/README.md) · [Jia et al. 2019](https://aclanthology.org/D19-1423/)

## Tested cost

These are median query wall times in milliseconds from six rotated repetitions after one warmup per method on an Apple M2, macOS 27.2.1, Python 3.12.8, single-thread CPU. Times include building the search, tokenization, inference and assembling the result after model startup. The recorded startup took 6.9 seconds. The collision-heavy case systematically adds case variants to four positions.

| Same query | Exhaustive fixed slots | Exhaustive packed | Auto | Covered by packed / auto |
|---|---:|---:|---:|---:|
| Stable demo | 28.11 ms | 17.85 ms | 28.36 ms | 27 / 27 |
| Flip demo | 6.86 ms | 6.83 ms | 6.82 ms | 4 / 4 |
| Unknown demo | 6.99 ms | 6.87 ms | 6.79 ms | 2 / 2 of 4 |
| 256 case-distinct assignments | 204.16 ms | 118.78 ms | 204.99 ms | 256 / 256 |
| 1,296 case-rich assignments | 2,149.74 ms | 583.07 ms | 23.96 ms | 1,296 / 1,296 |
| Same case, budget 15 beyond original | 24.29 ms | 10.73 ms | 24.28 ms | 16 / 1,296 |

In the case-rich full run, 16 representative predictions covered 1,296 assignments. The median query was 24.3 times faster than packed exhaustive evaluation. With room for 15 representative predictions beyond the original, packed enumeration returned unknown and the partition covered the complete family. The 256 case-distinct inputs used the same 256 predictions in both exhaustive and auto modes. The optimization therefore helps when supplied options collapse under the tokenizer rule. [Raw timing samples, coverage and margins](results.json)

~~~bash
topic=research/verification-representations/neural/sentiment-stability
python3.12 -B -m unittest discover -s "$topic" -v
python3.12 -B "$topic/check.py" --demo flip --json
python3.12 -B "$topic/bench.py" --repeats 6 --output /tmp/sentiment-stability-results.json
~~~
