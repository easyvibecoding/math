# 數獨的最短環與第二解

[English](README.md) · 繁體中文 · [Math 研究索引](../../README.zh-TW.md)

[![研究驗證](https://github.com/easyvibecoding/math/actions/workflows/research.yml/badge.svg)](https://github.com/easyvibecoding/math/actions/workflows/research.yml)

**A Girth Threshold for Another-Solution Sudoku** 由 Chia Chuan Hsu 許嘉銓與 GPT-6.2 Sol 署名。論文研究空格形成的最短環，以及它怎樣影響第二解判定與精確計數。

[圖解論文 PDF](paper/sudoku-girth.pdf) · [XeLaTeX 原稿](paper/sudoku-girth.tex) · [Lean 4 證明與重跑方法](formal/README.zh-TW.md) · [GPT-6.2 Astra 核驗紀錄](research/astra-verification.md)

[第二篇 候選數壓縮（PDF）](paper/candidate-excess.pdf) · [第三篇 最短環界線與全域支援（PDF）](paper/sharp-girth.pdf) · [成果與重跑方法](research/followups.md)

## 最短環的複雜度分界

把每個空格畫成一條連接橫排和直排的線，圖中最短的環長記為 $g$。論文把空格限在最上方一排宮內，每宮只用第一條直排，每個橫排、直排或宮最多三個空格。盤面邊長為 $s$ 時，空格圖最多有 $2\sqrt{s}$ 個頂點。

- 對每個固定的 $0<\alpha<1/2$，即使要求 $g>s^\alpha$，第二解判定仍是 NP 完全。計算全部解或計算已知解以外的解都是 #P 完全，歸約保留精確解數。困難案例的三候選格在圖上形成誘導匹配。每個候選值都能用在任何包含它、至多 $\lfloor s^\alpha\rfloor$ 個區域的局部填法中。
- 當 $g=\Omega(\sqrt{s}\log\log s/\log s)$ 時，可以在多項式時間內算出總解數。以 $s$ 的固定冪次衡量，分界是 $1/2$。像 $g\ge\sqrt{s}/(\log s)^2$ 這樣更細的界線仍是開放問題。

其中一題有 **828,100 個橫排，恰好 5 組解**。單獨指定任何一個候選值，只要選的橫排、直排或宮合計至多 95 個且包含該格，就能填出一致的局部解。五組解由等價圖上的精確覆蓋驗算，最短環長 96 則給出 95 個區域的保證。Lean 4 核對形式化指南列出的引理，完整歸約與時間分析見論文。 [英文證明稿](research/three_candidate_sudoku.md) · [計數與環長驗證](research/local_consistency_verification.json)

## 4×4 數獨唯一解研究

標準 4×4 數獨的每個橫排、直排和 2×2 宮都要各有一個 1、2、3、4。盤面用 `0` 表示空格，`/` 分隔橫排。

## 只看題目就能判定唯一解

每次在空格排除同一橫排、直排和宮裡已出現的數字。有一格只剩一個候選就填入，再重複檢查。**4×4 數獨恰好在這個過程能填滿時有唯一解。** 卡住時，題目有多解或無解。程式也會辨認原本就有衝突的提示。

下面兩題的提示位置一樣。僅改第三排第二格的數字，就從兩個解變成一個解。

| 盤面 | 解數 |
| --- | ---: |
| `0004/3000/2100/0000` | 2 |
| `0004/3000/2300/0000` | 1 |

在第二題，左上角的橫排排除了 `4`，直排排除了 `2`、`3`，所以先填 `1`。每次填入的都是所有解都必須用的數字，因此填滿的合法盤面就是唯一解。對另一個方向，程式檢查了兩個代表盤型的所有挖法。任何唯一解題目都能由其中一種挖法經對稱變換取得。對稱操作保留候選數字的限制，在有解的盤面上，先填哪個已確定的格子都會保留其餘已確定的選項。

## 已知完整答案時的挖空公式

依照數字重新編號、交換同一宮帶內的橫排或直排、交換宮帶及轉置，288 張完整盤面可以歸入兩個代表盤型。程式對每個代表盤面逐一標定 65,536 種保留方式的解數，再從唯一解與多解的分界提取布林規則。

| 代表盤面 | 等價完整盤面 | 唯一解挖法 | 保留規則數 |
| --- | ---: | ---: | ---: |
| `1234/3412/2143/4321` | 96 | 41,401 | 14 |
| `1234/3412/2341/4123` | 192 | 50,027 | 26 |

把保留的格子記為集合 $M$，每條規則指定一組格子 $D$。**每一組 $D$ 至少留一格，就有唯一解。** 可寫成 $\bigwedge_D [M \cap D \ne \varnothing]$。

提取方法是找出仍然多解、但只要再加任何一格提示就成為唯一解的保留方式。把這種保留方式剩下的空格記為一組 $D$。如果把這組全挖空，至少會留下兩個解。如果題目有多解，一定能逐格加提示到這樣的邊界，因此也一定會漏掉其中一組。這些組也稱為最小不可避免集合（minimal unavoidable sets）。[McGuire、Tugemann 與 Civario 的數獨論文](https://arxiv.org/abs/1201.0749)

例如第一個代表盤面的第 1、2 橫排與第 1、3 直排交會處形成一組四格。如果四格都挖空，就是 `0204/0402/2143/4321`。這題可以互換四個空格裡的 `1` 和 `3`，雖然已經給了 12 個提示，仍有兩個解。

## 實測數量

| 項目 | 數量 |
| --- | ---: |
| 完整盤面 × 保留方式 | 18,874,368 |
| 保留方式產生的不同盤面 | 15,802,049 |
| 不同的唯一解盤面 | 13,579,680 |
| 不同的多解盤面 | 2,222,369 |
| 提示沒有重複衝突、但整題無解的盤面 | 45,754,176 |

唯一解最少需要 **4 個提示**，共有 25,728 個四提示唯一解盤面。能完成的盤面有 **13 個以上提示**時必有唯一解。另有 85,632 個唯一解盤面，拿掉任意一個提示就變成多解，這些盤面使用 4 到 6 個提示。計數包含全空和完整盤面。

解數用「完整答案在哪些格相同」算出，再以逐格交集重算代表表。研究時也用逐格生成的另一套完整盤面直接枚舉全部 18,874,368 種挖法，按提示數得到相同的計數。兩種判定規則都逐筆通過 131,072 個代表樣本。

## 重跑與資料

用 Python 3.10 或更新版本，在本資料夾執行。

```sh
python3 sudoku4.py analyze
python3 sudoku4.py check '0004/3000/2300/0000'
python3 sudoku4.py check '0004/3000/2100/0000'
```

`sudoku4-analysis.json` 是本次 `analyze` 的實跑結果，含每個提示數的計數及兩個代表盤面的 `clause_masks`。`check` 輸出解數、單候選規則的結果和最多兩個解。

`sudoku4-representatives.csv.gz` 含全部 131,072 筆代表樣本。每筆給出 `solution`、`clue_mask`、`puzzle`、`solution_count`。每個盤面從一張完整答案挖空而來，所以至少有一個解。解數為 1 的資料就是唯一解的正樣本。

提示遮罩與規則遮罩都以同一種方式編號。左上角是第 0 位，從左到右逐排掃描，右下角是第 15 位。若 `clue_mask & clause_mask` 有值，表示至少留了一個該組的格子。資料可用同一指令重建。

```sh
python3 sudoku4.py dataset | gzip -n > sudoku4-representatives.csv.gz
```

## 廣義數獨的第二解問題

NP 完全性適用於尺寸可以隨輸入增長的數獨族。宮格邊長為 $n$ 時，盤面為 $n^2\times n^2$。任一固定尺寸的盤面種類都有限。我們研究的是給定題目與一個合法完整解之後，判斷是否還有第二個解。這項判定是 NP 完全的，反過來問已知解是否唯一，則對應 coNP 完全的判定。[Yato 與 Seta 的論文](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e86-a_5_1052/_p)

### 9×9 的反例

沿用方形宮格，從 4×4 往上是 9×9。實測找到一題有 32 個提示的唯一解題目。只填候選數字剩一個的格子會留下 49 格，再加上「某個數字在一個橫排、直排或宮只剩一個位置」仍留下 32 格。去掉左上角的 `6`，同一題變成 3 個解。16×16 也測到兩種單一候選規則都卡住的唯一解盤面。

### 兩個候選時的解數公式

給定一個完整解，用盡上述兩種填法後，如果每個空格都恰有兩個候選，就能算出全部解數。考慮其中一個橫排、直排或宮。若它有 $k$ 格空格，也恰好缺 $k$ 個數字。每個缺的數字都有至少兩個可能位置，而所有候選加起來只有 $2k$ 個，因此每個數字恰好有兩個位置。

把同一數字的兩個可能位置連起來。已知解在兩個位置裡選了一個。要換就得兩格一起換，否則那個數字會重複或消失。相連的格子因此形成一組，每組都能獨立選擇照原解填或一起換。若有 $c$ 組，總解數就是 **$2^c$**。只換一組即可構造第二解。

| 驗證題目 | 剩餘空格 | 可獨立交換的組數 | 精確解數 |
| --- | ---: | ---: | ---: |
| 9×9 | 18 | 3 | 8 |
| 16×16 | 32 | 8 | 256 |

這個公式只需檢查各區域的候選位置，再走過格子之間的連線。有三個以上候選的盤面目前由分支搜尋確認有沒有第二解。新程式也核對了先前 131,072 筆 4×4 樣本的唯一解標籤，其中 27,602 筆符合兩候選條件，公式算出的解數逐筆與原資料相同。

### 對照 NP 完全性證明的轉換

拉丁方只要求每個數字在橫排和直排各出現一次。程式實作了 Yato 將 $n\times n$ 部分拉丁方轉成 $n^2\times n^2$ 數獨的構造，每一個拉丁方的解都對應數獨的一個解。程式逐一查對了 11,776 個提示無重複的 3×3 部分拉丁方和轉成 9×9 後的完整解集合。其中 5,592 個有唯一解、244 個有多解、5,940 個無解。另以 4×4 拉丁方驗證了轉成 16×16 後分別有 576、1、0 解的三個案例。[Yato 的完整構造](https://zanotti.univ-tln.fr/ALGO/I51/SudokuNP-complet.pdf#page=24)

### 重跑廣義實驗

```sh
python3 -B study_generalized.py
python3 -B sudoku_general.py check '610039400/040020083/020004000/001008060/086900241/000000070/802006000/130090600/004307800'
python3 -B sudoku_general.py embed '000/001/012'
```

`sudoku-general-study.json` 收錄原題、最多兩個解、兩種填法各剩幾格、可一起交換的格子座標，以及已查到的完整解數。`check` 可用 `--reference` 傳入已知合法解以啟用兩候選公式。輸入仍用 `0` 表示空格，`A` 到 `Z` 表示 10 到 35。也可以傳入整數矩陣的 JSON。如果 `check` 用分支搜尋找到第二解就停止，`exact_solution_count` 會是 `null`。

## 兩候選與三候選的複雜度分界

每格最多兩個候選時，可以用多項式時間算出全部解數。放寬到三個候選，即使先給一個合法解，判斷有沒有第二解仍是 NP 完全。基礎分界已能由先前研究的構造推出。這裡的直接構造也能產生恰好有 $K$ 個解的題目，讓空格數隨 $\log K$ 成長。 [文獻與逐步證明核對](research/novelty_and_proof_audit.md)

## 重編論文與重跑驗證

安裝 TikZ 與 Noto Serif CJK TC 後，在 Math 的 `research/sudoku-girth` 執行以下指令。也可從 Math 根目錄用 `bash scripts/check-sudoku.sh` 一次核對原論文及兩篇後續論文的四份報告。 [候選數與計數驗證](research/three_candidate_verification.json) · [局部支援驗證](research/local_consistency_verification.json)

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
