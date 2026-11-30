# 長環平面圖的精確計數

[English](README.md) · 繁體中文

這份研究稿把數獨用過的兩個方向移到平面圖。先把長路徑壓縮，估計剩下多少互相牽制的選擇。再反過來把邊拉長，構造環很長、精確計數仍然困難的圖。 [英文 PDF](planar-counting.pdf) · [XeLaTeX 原稿](planar-counting.tex)

## 三個計數問題

- **獨立集**是選一些頂點，彼此之間都沒有邊。
- **匹配**是選一些邊，彼此都不共用頂點。
- **最大匹配**是邊數最多的匹配。這裡要數的是能達到最大邊數的配法有幾種。

對有 $n$ 個頂點、最短環長 $g$ 的平面圖，三種精確計數皆可在 $2^{O(\sqrt{n/g})}\operatorname{poly}(n)$ 時間完成。當 $g$ 至少達到 $n/(\log n)^2$ 的量級時，就是多項式時間。用放大後的方格圖可達到對應的樹寬上界，最佳計數時間仍待確定。 [平面分隔定理](https://doi.org/10.1137/0136016)

另一方面，對任一固定 $0<\alpha<1$，即使限制在平面二分圖、每個頂點的度數都是 2 或 3，且 $g>n^\alpha$，精確計數仍是 #P 完全。Vadhan 與 Xia 等人的成果提供受限制圖類的起點。這份稿件的歸約把環長拉到隨圖大小成長，並說明怎樣從長環圖的計數用餘數還原原答案。 [Vadhan](https://doi.org/10.1137/S0097539797321602) · [Xia、Zhang 與 Zhao](https://doi.org/10.1016/j.tcs.2007.05.023)

## 新結果｜刪掉任一頂點仍連通

平面、二分、度數為 2 或 3、最短環長大於 $N^\alpha$ 的條件都保留，還能令查詢圖**雙連通**。對連通的來源圖，最大匹配個數仍可從一次查詢精確還原。另一個多質數版本使每張查詢圖的 $N/g$ 至多為來源圖規模的九倍。要求再高一級的三連通時，簡單平面二分圖的最短環長至多為 4。 [新論文 PDF](biconnected-counting.pdf) · [原稿](biconnected-counting.tex)

驗證包含 9 組兩端點構件、8 個來源圖的完整還原，以及 20 個至多六頂點的連通平面二分次三度圖。星形來源圖的長環算例有 30,946 點、最短環長 254，還原出 3 種最大匹配。Lean 4 核驗一次查詢的餘數回復、質因數下界、每個質數至多排除一個候選，以及如何將局部繞路組合成刪點後的全圖連通。平面畫法與匹配對應在論文中有構造證明。 [構造](biconnected_reduction.py) · [重跑驗證](verify_biconnected_reduction.py) · [結果](biconnected-verification.json) · [Lean](BiconnectedRecovery.lean)

Python 驗證用 NetworkX 3.5。從數學 Repo 根目錄執行。

```sh
python3 -B research/graph-counting/verify_biconnected_reduction.py | diff -u research/graph-counting/biconnected-verification.json -
lake build BiconnectedRecovery
```

## 延伸研究｜最大匹配只查一次

新稿用一種單接口構件填掉所有度數為 1 的點，仍可用同一個模數讀回原始答案。對每個固定的 $0<\alpha<1$，目標圖保持平面、二分、所有點的度數為 2 或 3，最短環長 $g>N^\alpha$。原稿在有 $\ell$ 個葉節點時需查 $\ell+1$ 次，新構造只需查一次。三點路徑的實例從 7 次降為 1 次，得到含 7,471 個頂點、最短環長 50 的圖，餘數還原為 2 種最大匹配。

第二種構造改用多個小質數，各查一張更緊湊的圖。每張查詢圖的 $N/g$ 至多為原圖頂點與邊總數的 $3/2$。這給出了執行時間的傳遞定理，也把來源圖的時間下界變成可以單獨研究的問題。 [延伸論文](one-query.pdf) · [XeLaTeX](one-query.tex) · [結果 JSON](one-query-verification.json)

驗證器核對 15 組新構件的兩個邊界狀態、55 個來源圖，以及 167 次緊湊餘數查詢。Lean 4 證明從構件計數還原一次查詢的答案，以及從各質數餘數還原精確值。圖的構造、組合計數雙射、環長及時間界限的證明收在 PDF。 [構造程式](leaf_caps.py) · [驗證器](verify_leaf_caps.py) · [Lean 原始碼](LeafCapResidues.lean)

Miklós 與 Krész 的 arXiv 預印本已撤回。Langlois-Rémillard 與 Müßig 在 2026 年的 Proposition 18 重證一般平面二分圖的最大匹配計數困難性。新稿採用 Xia 等人的已發表結果作為硬度起點，延伸重點是長環、無葉與查詢數。 [2026 論文](https://arxiv.org/html/2607.24668v1) · [撤回紀錄](https://arxiv.org/abs/2001.01493) · [Xia 等人](https://doi.org/10.1016/j.tcs.2007.05.023)

從本資料夾重跑。

```sh
python3 -B verify_leaf_caps.py | diff -u one-query-verification.json -
xelatex -halt-on-error one-query.tex
xelatex -halt-on-error one-query.tex
```

從數學 Repo 根目錄執行 `lake build LeafCapResidues` 核對此篇的 Lean 證明。

## 可檢查的例子

一條三點路徑原本有 2 個最大匹配。換成長構件後，圖有 1,063 個頂點、最短環長 78，最大匹配共有 604 個。把 604 除以 301，餘數正好是 2。另有一個實驗把構造的葉節點全部補成度數為 2 或 3，使用多個長環圖的計數還原同一個答案。

驗證器對階數 0 到 4 的全部 76 張帶標號簡單圖，各自核對普通計數與最大匹配的餘數公式，也逐一核對了 48 個構件邊界狀態。Lean 4 檢查兩種路徑餘數、模數互質，以及最大匹配的最後一步取餘數。完整的圖論構造和複雜度證明見 PDF。 [驗證報告](verification.json) · [Python 驗證器](verify.py) · [Lean 原始碼](Residues.lean)

## 重跑

Python 驗證與 PDF 編譯從本資料夾執行。Python 驗證只用標準函式庫。

```sh
python3 -B verify.py | diff -u verification.json -
xelatex -halt-on-error planar-counting.tex
xelatex -halt-on-error planar-counting.tex
```

依 [專案說明](../../README.zh-TW.md) 備妥工具後，從 Repo 根目錄執行 `lake build Residues` 核對 Lean 證明。

## Zenodo DOI

- One-Query Maximum-Matching Counting in Biconnected High-Girth Graphs · [10.5281/zenodo.24682389](https://doi.org/10.5281/zenodo.24682389)
- Counting Maximum Matchings in High-Girth Planar Graphs with One Query · [10.5281/zenodo.24682406](https://doi.org/10.5281/zenodo.24682406)
- Exact Counting in Planar Graphs of Growing Girth · [10.5281/zenodo.24682419](https://doi.org/10.5281/zenodo.24682419)
