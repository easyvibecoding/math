# A Girth Threshold for Another-Solution Sudoku

English · [繁體中文](README.zh-TW.md) · [Math research index](../../README.md)

[![Research checks](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

**A Girth Threshold for Another-Solution Sudoku**, by Chia Chuan Hsu (許嘉銓) and GPT-6.2 Sol, studies how the shortest cycle formed by blank cells affects the complexity of testing for a second solution and counting completions.

[Illustrated paper (PDF)](paper/sudoku-girth.pdf) · [XeLaTeX source](paper/sudoku-girth.tex) · [Lean 4 proofs and reproduction instructions](formal/README.md) · [GPT-6.2 Astra verification report](research/astra-verification.md)

[Follow-up paper on candidate compression (PDF)](paper/candidate-excess.pdf) · [Follow-up paper on sharpness and global support (PDF)](paper/sharp-girth.pdf) · [Reproduction guide](research/followups.md)

## The girth threshold

Draw an edge between a row and a column for every blank. The **girth** $g$ is the length of the shortest cycle in this graph. The paper places blanks in the top band and the first column of each box, with at most three blanks per row, column, or box. For a board of side $s$, at most $2\sqrt{s}$ rows and columns can contribute vertices.

- For every fixed $0<\alpha<1/2$, testing for a second solution remains NP-complete even when $g>s^\alpha$. Counting all completions or counting alternatives to a supplied solution is #P-complete under reductions that preserve exact counts. In the hard instances, the three-candidate edges form an induced matching. Any candidate fits within every group of at most $\lfloor s^\alpha\rfloor$ rows, columns, or boxes that contains its cell.
- When $g=\Omega(\sqrt{s}\log\log s/\log s)$, the paper gives a polynomial-time algorithm that counts all completions. The boundary among fixed powers of $s$ is $1/2$. Finer promises such as $g\ge\sqrt{s}/(\log s)^2$ remain open.

One example has **828,100 rows and exactly five completions**. Every candidate, considered separately, fits within any group of up to 95 rows, columns, or boxes that contains its cell. Exact cover checks the five completions on the equivalent graph, and its girth of 96 gives the guarantee for 95 units. Lean 4 checks the component lemmas listed in the formalization guide. The full reduction and runtime analysis are written out in the paper. [Detailed proof](research/three_candidate_sudoku.md) · [Counting and girth checks](research/local_consistency_verification.json)

## Unique solutions in 4×4 Sudoku

In standard 4×4 Sudoku, every row, column, and 2×2 box contains each of the digits 1 through 4 exactly once. The examples use `0` for blanks and `/` to separate rows.

### Testing uniqueness from the clues alone

For each blank, eliminate the digits already present in its row, column, and box. Fill any blank with one remaining candidate and repeat. **A 4×4 Sudoku has a unique solution exactly when this process fills the board.** If it gets stuck, the puzzle has multiple solutions or none. The program also detects conflicting clues.

These two puzzles have clues in exactly the same positions. Changing the second entry in the third row changes the solution count from two to one.

| Puzzle | Solutions |
| --- | ---: |
| `0004/3000/2100/0000` | 2 |
| `0004/3000/2300/0000` | 1 |

In the second puzzle, the top-left cell's row rules out `4` and its column rules out `2` and `3`, so the first move fills in `1`. Every move is forced in all completions, so a completed legal board is the unique solution. For the converse, the program checks every clue subset of two representative boards. Every uniquely solvable puzzle arises from one of those subsets by symmetry. Symmetries preserve candidate constraints, and filling one forced cell in a solvable puzzle preserves the other forced moves.

### Which clues to keep when the solution is known

Digit relabeling, swaps within bands or stacks, swaps of entire bands or stacks, and transposition divide the 288 completed boards into two symmetry classes. For each representative, the program counts completions for all 65,536 clue subsets and extracts Boolean rules at the boundary between one and multiple solutions.

| Representative board | Equivalent completed boards | Uniquely solvable clue subsets | Clue rules |
| --- | ---: | ---: | ---: |
| `1234/3412/2143/4321` | 96 | 41,401 | 14 |
| `1234/3412/2341/4123` | 192 | 50,027 | 26 |

Let $M$ be the set of retained cells. Each rule specifies a set of cells $D$. **The puzzle has a unique solution exactly when at least one clue from every $D$ is retained.** Equivalently, $\bigwedge_D [M \cap D \ne \varnothing]$.

To find these sets, take a clue subset with multiple solutions that becomes uniquely solvable upon adding any one missing clue. Its blank cells form a set $D$. Leaving all of $D$ blank allows at least two solutions. Conversely, any clue subset with multiple solutions can be extended to such a boundary by adding clues one at a time while preserving multiple solutions. It therefore misses one of these sets. The sets are called *minimal unavoidable sets*. [McGuire, Tugemann, and Civario](https://arxiv.org/abs/1201.0749)

For example, the cells at the intersections of rows 1 and 2 with columns 1 and 3 form one such set on the first representative. Leaving exactly those four cells blank yields `0204/0402/2143/4321`. Swapping `1` and `3` in the four blanks gives the other solution, even with 12 clues.

### Enumeration results

| Quantity | Count |
| --- | ---: |
| Completed board and clue subset pairs | 18,874,368 |
| Distinct puzzles arising from those pairs | 15,802,049 |
| Distinct puzzles with one solution | 13,579,680 |
| Distinct puzzles with multiple solutions | 2,222,369 |
| Puzzles with no conflicting clues and no solution | 45,754,176 |

The minimum for a unique solution is **four clues**, and 25,728 four-clue puzzles attain it. Every solvable puzzle with **at least 13 clues** has a unique solution. There are 85,632 minimal uniquely solvable puzzles, for which removing any clue gives multiple solutions. They use four to six clues. The counts include empty and completed boards where applicable.

The program counts completions by checking which cells agree with each completed board and recomputes the representative tables by intersecting cell constraints. A separate enumeration generated completed boards cell by cell and checked all 18,874,368 pairs, obtaining the same counts by clue count. Both uniqueness rules agreed on all 131,072 representative samples.

### Reproducing the 4×4 experiments

Run these commands from `research/sudoku-girth` in the Math checkout with Python 3.10 or later.

```sh
python3 sudoku4.py analyze
python3 sudoku4.py check '0004/3000/2300/0000'
python3 sudoku4.py check '0004/3000/2100/0000'
```

The output of `analyze` is recorded in [sudoku4-analysis.json](sudoku4-analysis.json). It includes counts by number of clues and the `clause_masks` for the two representatives. The `check` command reports the solution count, whether the single-candidate rule finishes, and up to two solutions.

[sudoku4-representatives.csv.gz](sudoku4-representatives.csv.gz) contains all 131,072 representative samples. Each record includes `solution`, `clue_mask`, `puzzle`, and `solution_count`. Each puzzle is formed by removing clues from a complete board and therefore has at least one solution. A count of 1 marks a uniquely solvable sample.

Clue masks and rule masks use row-major order, with the top-left cell at bit 0 and the bottom-right cell at bit 15. A nonzero `clue_mask & clause_mask` means at least one clue from that set is present. Rebuild the dataset with the following command.

```sh
python3 sudoku4.py dataset | gzip -n > sudoku4-representatives.csv.gz
```

## The second-solution problem for generalized Sudoku

For box side length $n$, the board is $n^2 \times n^2$. The complexity result concerns this growing family. Each fixed board size has finitely many puzzles. Given a puzzle and a valid completion, deciding whether a different completion exists is NP-complete. Deciding whether the supplied completion is unique is coNP-complete. [Yato and Seta](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p)

### Where the single-candidate rule stops

A 9×9 example with 32 clues has a unique solution. Filling cells that have only one candidate leaves 49 blanks. Also filling a digit when it has only one possible position in a row, column, or box leaves 32 blanks. Removing the top-left `6` from the original puzzle gives three solutions. We also found a uniquely solvable 16×16 puzzle on which both rules stop before the board is full.

### The solution count with two candidates per blank

Suppose one completion is known and each blank still has exactly two candidates after applying both single-placement rules. A row, column, or box with $k$ blanks is missing $k$ digits. Each missing digit has at least two possible positions, and there are $2k$ candidate entries in the unit. Each missing digit therefore has exactly two possible positions.

Connect those two positions for every missing digit in each unit. The known solution chooses one position in each pair. Changing that choice requires the two cells to change together to avoid repeating or omitting the digit. Every connected component can independently keep its current choices or swap them. With $c$ components there are **$2^c$ solutions**. Swapping one component constructs a second solution.

| Verification puzzle | Remaining blanks | Independently swappable components | Exact solutions |
| --- | ---: | ---: | ---: |
| 9×9 | 18 | 3 | 8 |
| 16×16 | 32 | 8 | 256 |

The algorithm examines candidate positions in each unit and traverses the connections between cells. For puzzles with a blank that has three or more candidates, the checker uses branching to look for a second solution. In the earlier set of 131,072 representative 4×4 samples, 27,602 met the two-candidate condition. Every count from the formula matched the original data.

### Checking the reduction used in the NP-completeness proof

In a Latin square, each symbol occurs once in each row and column. The program implements Yato's reduction from an $n \times n$ partial Latin square to an $n^2 \times n^2$ Sudoku. Each completion of the Latin square corresponds to one Sudoku completion. The program compared the full completion sets for 11,776 partial 3×3 Latin squares with nonconflicting clues and their 9×9 Sudoku images. Of these, 5,592 had one solution, 244 had multiple solutions, and 5,940 had none. Three additional reductions from 4×4 Latin squares to 16×16 Sudoku yielded 576, 1, and 0 solutions. [Yato's construction](https://zanotti.univ-tln.fr/ALGO/I51/SudokuNP-complet.pdf#page=24)

### Reproducing the generalized experiments

```sh
python3 -B study_generalized.py
python3 -B sudoku_general.py check '610039400/040020083/020004000/001008060/086900241/000000070/802006000/130090600/004307800'
python3 -B sudoku_general.py embed '000/001/012'
```

The full inputs, up to two completions, the number of blanks remaining after each propagation rule, the swappable cell coordinates, and any exact counts appear in [sudoku-general-study.json](sudoku-general-study.json). Pass a valid completion to `check` with `--reference` to enable the two-candidate formula. Input uses `0` for blanks and `A` through `Z` for 10 through 35. A JSON integer matrix also works. If branching stops as soon as it finds a second solution, `exact_solution_count` is `null`.

## The complexity threshold between two and three candidates

With at most two candidates per blank, all solutions can be counted in polynomial time. With at most three, deciding whether a supplied solution has an alternative remains NP-complete. The basic threshold follows from prior constructions. The direct construction here also realizes puzzles with exactly $K$ solutions using a number of blanks that grows as $\log K$. [Literature and proof audit (Traditional Chinese)](research/novelty_and_proof_audit.md)

## Reproduce the paper and checks

With TikZ and Noto Serif CJK TC installed, run these commands from `research/sudoku-girth` in the Math checkout. The two Python commands reproduce the [candidate-width report](research/three_candidate_verification.json) and the [local-support report](research/local_consistency_verification.json). From the Math root, `bash scripts/check-sudoku.sh` also checks the reports for both follow-up papers.

```sh
mkdir -p paper/build
xelatex -halt-on-error -output-directory=paper/build paper/sudoku-girth.tex
xelatex -halt-on-error -output-directory=paper/build paper/sudoku-girth.tex
python3 -B -m research.verify_three_candidates
python3 -B -m research.verify_local_consistency
```

## Zenodo DOI

- Exact Sudoku Counting by Candidate Excess · [10.5281/zenodo.24682652](https://doi.org/10.5281/zenodo.24682652)
- Globally Supported Candidates in High-Girth Sudoku · [10.5281/zenodo.24682668](https://doi.org/10.5281/zenodo.24682668)
- A Girth Threshold for Another-Solution Sudoku · [10.5281/zenodo.24682676](https://doi.org/10.5281/zenodo.24682676)
