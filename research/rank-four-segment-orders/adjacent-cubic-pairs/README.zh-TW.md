# 沒有共同鄰線的相鄰三度支撐線

[English](README.md) · 繁體中文 · [本機論文 PDF](paper.pdf) · [TeX](paper.tex) · [三角形消去](../cubic-triangles/README.zh-TW.md)

固定保留的支撐線與指定接點時，兩條相鄰三度線若各接兩條不同的舊線，可以先求各自允許的共同接點區域。每側至多 48 個由嚴格線性不等式描述的開多邊形。兩側有一對區域相交就能補回，反之無法補回。支援有界、半無界及整條線的容許窗。找到可行有理區域便能還原有理畫法。

若兩條新線都把共同接點放在單點區塊，四條遠端容許半線的方向會給出一個通用充分條件。兩個方向區間相交時，任一泛位置底圖皆能補回。方向區間分離時，可以把底圖排成彼此不相容的窄錐形，讓共同接點無法同時落在兩條線的外側。

正反對照是一張三連通、無三角形的十四支撐線載體。一份底圖的 64 組線性分支全數排除，另有不靠求解器的窄錐證明。保留同一張載體、同一分組和四個半線方向，移動底圖後可取得 34 點、20 線段的有理畫法。重播用點積讀回 1,480 對點與線段，並檢查 18 組單點選擇、開區間邊界與跨零容許窗。Lean 4 核對區間上下界、倒數座標和純量窄錐障礙。

保留舊線段的換圖仍過不了窄錐障礙。若只保留原隸屬並重建線段，分母 `1+8y/3` 的有理換圖會切過八條舊外環線段，卻能合法補回，兩條新線交於 `(2,9/56)`。正文也證明，若讓一個決定方向的舊接點通過無窮遠線，且換圖前後的約化圖都合法，就有一側能補回兩條線。

再加入四邊都受原分組保護的封閉框，可封住這份底圖的所有合法換圖。八個決定半線方向的接點都在框內，無窮遠線無法穿進去。這張 22 支撐線載體改用另一份底圖後，能畫成 58 點、32 線段。

定理處理固定底圖。一般辨識還要判斷底圖能否改畫成可相容的形狀。 [Dobler 等人，第 7 節](https://arxiv.org/html/2411.13985v4#S7)

## 重跑

~~~sh
dir=research/rank-four-segment-orders/adjacent-cubic-pairs
python3 -B "$dir/replay.py" > /tmp/rank-four-adjacent-cubic-pairs.json
cmp "$dir/results.json" /tmp/rank-four-adjacent-cubic-pairs.json
python3 -B "$dir/projective_replay.py" > /tmp/rank-four-adjacent-projective.json
cmp "$dir/projective-results.json" /tmp/rank-four-adjacent-projective.json
python3 -B "$dir/protected_replay.py" > /tmp/rank-four-adjacent-protected.json
cmp "$dir/protected-results.json" /tmp/rank-four-adjacent-protected.json
lake env lean -DwarningAsError=true "$dir/AdjacentCubicPairs.lean"
bash scripts/build-papers.sh /tmp/math-paper-preview "$dir/paper.tex"
~~~

[完整原隸屬與有理座標](results.json) · [Lean 4 證明](AdjacentCubicPairs.lean) · [換圖完整證據](projective-results.json) · [四邊形框的完整證據](protected-results.json)
