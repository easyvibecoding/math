# 偶數雙線環的有理構造

[English](README.md) · 繁體中文 · [論文](paper.pdf) · [TeX](paper.tex)

定理 1 處理可任意延長的偶數雙線環。每一層含兩條支撐線，任意相鄰兩層之間四個指定接點齊全。若同一層兩條線都採混合分組，必須採同一種配對。

- 八層起，若可重標軌道讓所有混合分組一致，就有多項式時間的有理構造。
- 十層起，只要有一層兩條線都採非混合分組，即使存在反相也能實現。
- 偶、奇兩類只有一類反相，且每層至少有一條混合線時，若未反相類的全混合層與反相類的單混合層相鄰，也可實現。

構造先選兩組交替方向的接觸帶，再用微小斜率分開原本相接的端點。有反相時，以一對略微不平行的線調整側別。論文也證明某些反相確實無法用全平行線對實現。一般秩四、點度二的辨識複雜度仍未分類。

## 重跑

在 Repository 根目錄執行。使用 Python 3 和 Lean 4.19.0。

~~~sh
dir=research/rank-four-segment-orders/two-separator/strip-rings
python3 -B "$dir/replay.py" | diff -u "$dir/results.json" -
lake env lean -DwarningAsError=true "$dir/StripRings.lean"
bash scripts/build-papers.sh /tmp/math-strip-rings "$dir/paper.tex"
~~~

JSON 保存精確有理支撐線與逐點段檢查，另列長度四至七的區間、斜率與平移控制。Lean 核對交會式、相接端點的一階符號與反相符號。任意長度的構造與忠實解碼在正文證明。獨立審閱只讀 PDF，三種情形都另行重建了精確對照。
