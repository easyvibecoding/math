# 長環平面圖的精確計數

這份研究稿把數獨用過的兩個方向移到平面圖。先把長路徑壓縮，估計剩下多少互相牽制的選擇。再反過來把邊拉長，構造環很長、精確計數仍然困難的圖。 [英文 PDF](planar-counting.pdf) · [XeLaTeX 原稿](planar-counting.tex)

## 三個計數問題

- **獨立集**是選一些頂點，彼此之間都沒有邊。
- **匹配**是選一些邊，彼此都不共用頂點。
- **最大匹配**是邊數最多的匹配。這裡要數的是能達到最大邊數的配法有幾種。

對有 $n$ 個頂點、最短環長 $g$ 的平面圖，三種精確計數皆可在 $2^{O(\sqrt{n/g})}\operatorname{poly}(n)$ 時間完成。當 $g$ 至少達到 $n/(\log n)^2$ 的量級時，就是多項式時間。用放大後的方格圖可達到對應的樹寬上界，最佳計數時間仍待確定。 [平面分隔定理](https://doi.org/10.1137/0136016)

另一方面，對任一固定 $0<\alpha<1$，即使限制在平面二分圖、每個頂點的度數都是 2 或 3，且 $g>n^\alpha$，精確計數仍是 #P 完全。Vadhan 與 Xia 等人的成果提供受限制圖類的起點。這份稿件的歸約把環長拉到隨圖大小成長，並說明怎樣從長環圖的計數用餘數還原原答案。 [Vadhan](https://doi.org/10.1137/S0097539797321602) · [Xia、Zhang 與 Zhao](https://doi.org/10.1016/j.tcs.2007.05.023)

## 可檢查的例子

一條三點路徑原本有 2 個最大匹配。換成長構件後，圖有 1,063 個頂點、最短環長 78，最大匹配共有 604 個。把 604 除以 301，餘數正好是 2。另有一個實驗把構造的葉節點全部補成度數為 2 或 3，使用多個長環圖的計數還原同一個答案。

驗證器對階數 0 到 4 的全部 76 張帶標號簡單圖，各自核對普通計數與最大匹配的餘數公式，也逐一核對了 48 個構件邊界狀態。Lean 4 檢查兩種路徑餘數、模數互質，以及最大匹配的最後一步取餘數。完整的圖論構造和複雜度證明見 PDF。 [驗證報告](verification.json) · [Python 驗證器](verify.py) · [Lean 原始碼](Residues.lean)

## 重跑

從本資料夾執行。Python 驗證器只使用標準函式庫。Lean 檢查使用本資料夾固定的 Lean 4.19.0 與 Mathlib。第一次重跑時先取得 Mathlib 快取。

```sh
python3 -B verify.py | diff -u verification.json -
lake exe cache get
lake env lean Residues.lean
xelatex -halt-on-error planar-counting.tex
xelatex -halt-on-error planar-counting.tex
```
