# 秩二 Gram 補全的可驗證逐項近似

[English](README.md) · 繁體中文 · [Zenodo v1](https://doi.org/10.5281/zenodo.24765625)

[論文 PDF](paper.pdf) · [TeX 原稿](paper.tex) · [Lean 4](GramGap.lean) · [近似證書](verification.json) · [困難度重跑](gap-verification.json)

把每個頂點配給一支二維單位向量。以 `D` 表示所有指定邊中，最大內積誤差可以降到多少。最大度數 2 的圖由路徑和環組成，每個固定精度都能在多項式時間內給出誤差證書。**最大度數 3 已是 NP-hard**。對固定正整數 `q`，即使環長至少 `3q`、已提供有理秩三 PSD 完成，判斷 `D = 0` 或 `D > 1/(1250 q²)` 仍然困難。取偶數 `q` 時，這些圖還是二分圖。

## 串並聯演算法

在等角圓周網格上，每個子圖只記兩個端點可能相差多少。串聯把兩組角度差相加，並聯取兩組共同允許的角度差。用精確整數卷積可以在約 `|E|(B+1)/epsilon` 位元運算內得到上下界，其中 `B` 是輸入有理數的位元長度上限，省略對數因子。下界能重跑空集合證書，上界附有理座標。此複雜度用準線性整數乘法，原型沿用 Python 自帶的乘法。

在 cactus graph 上，只要繞接點旋轉，就能把每個區塊的解無損拼起來。附帶的 `K₂,₃` 例子每個環都能各自達到精確解，三個環合起來時誤差至少為 `3/512`。

## 重跑與範圍

在本目錄以 Python 3.10 以上版本執行。

```sh
python3 -B gram_sp.py --self-test | diff -u verification.json -
python3 -B gap_replay.py | diff -u gap-verification.json -
proof_path=$(mktemp)
python3 -B gram_sp.py theta.json --epsilon 1/32 > "$proof_path"
python3 -B gram_sp.py theta.json --epsilon 1/32 --check "$proof_path"
```

精確重跑比較了 240 組卷積及 100 次獨立小網格窮舉，並拒絕 5 種被修改的證書。另核對了 1,099 張五點以下的有標籤圖，包括高秩見證與局部相位表。Lean 4 驗過串並聯的端點差等價、單邊相位誤差，以及兩個閉路誤差引理。完整圖歸約、圓周網格演算法和位元成本見論文。 [Lean 4 證明](GramGap.lean) · [論文](paper.pdf)
