# 兩個八線載體與相鄰支撐線消去規則

[English](README.md) · 繁體中文 · [本機論文](paper.pdf) · [TeX](paper.tex)

**兩個八線載體的區塊分法全部可實現。** 這是[上輪三接點切割](../three-contact-cuts/README.zh-TW.md)留下的 \(U\) 接 \(XZ\) 或 \(YZ\) 兩案。各有 6,561 種帶標籤分法。扣除對稱後是 3,321 與 6,561 種。程式用 655 與 1,262 組整數線方程重算每個指定接點與區塊順序，也逐類重建成原問題的點和線段。

**兩案共有的構造可以用於更大的圖。** 若相鄰的 \(P,Q\) 都接到 \(X\)，另外 \(P\) 接 \(Y\)、\(Q\) 接 \(Z\)，可讓它們貼近 \(X\) 接回。在 \(X\) 上的新接點共用兩個名額，在 \(Y,Z\) 各用一個名額。當 \(Y,Z\) 的可用區間包含對應舊交點，而 \(X\) 的兩個新接點只受同一個分界點限制時，刪掉 \(P,Q\) 不改變可解性。區間端點的情況可以靠確切的符號判定。這條規則可用在規模無上限的三連通圖。

每案有 2,916 種分法讓兩對支撐線都無法直接套上舊交點在區間內的條件。這些分法也都有完整有理見證。帶兩個非單線側的標記路徑分支，最小未決規模已是九線。下一個具體例子是兩側各為一個私有三角形，兩側各有一條私有線同時接 \(X,Z\)。原問題的一般複雜度仍開放。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

從 Repo 根目錄用 Python 3.12、Lean 4.19.0 執行。

~~~sh
set -o pipefail
topic=research/rank-four-segment-orders/eight-line-cuts
python3 -B "$topic/verify.py" | diff -u "$topic/results.json" -
python3 -B "$topic/verify.py" --all-literal | diff -u "$topic/literal-results.json" -
python3 -B "$topic/flat_pair.py" | diff -u "$topic/flat-results.json" -
python3 -B "$topic/build_certificates.py" | diff -u "$topic/certificates.json" -
lake env lean -DwarningAsError=true "$topic/AdjacentPair.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$topic/paper.tex"
~~~

指定 `--case XZ --witness 00000000` 可輸出一種完整分法的線方程、有理點與線段。Lean 檢查交點公式、端點移動方向、共用分界點的純順序引理，以及一項不相容條件。幾何微擾、刪除規則及有限證書的覆蓋論證在正文。
