# 任意大的三維正交實現平面障礙

[English](README.md) · 繁體中文

[論文 PDF](paper.pdf) · [TeX 原稿](paper.tex) · [Lean 4](OrthogonalCycleObstructions.lean) · [精確坐標檢查器](verify.py) · [Zenodo v1](https://doi.org/10.5281/zenodo.24762183)

把兩個環與一列三角形接起來，對每個 `m >= 5` 得到一張有 `3m` 個頂點的平面圖。每個頂點最多接四條邊。若用相異的三維射線來滿足每條邊的正交性，沿內圈走時，每一站的平方內積只能持平或縮小。繞一圈回來就必須每步都持平，這又迫使兩個不同頂點用上同一條射線。

刪掉內圈任一條邊後，整張圖就能以相異有理射線實現。因此任何不可實現子圖都得保留整個內圈。即使限制為平面、可三著色、不含四環、路徑寬度至多五且度數至多四的圖，仍有任意大的極小障礙。排除適用於實數與複數三維。坐標構造滿足所有指定邊，並容許額外的正交關係。

已知方法曾在固定構造中用迴圈造成矛盾，也能產生含有同一小型障礙的無限圖族。這裡量到的是最小障礙本身必須隨環長增大。[Uijlen–Westerbaan，命題 22](https://arxiv.org/html/1412.8544v1#S3) · [Svozil，定理 11 與附錄 S3.2.1](https://arxiv.org/html/2607.04289v3)

## 重跑

從專案根目錄執行。需要 Lean 4.19.0、Mathlib、Python 3 與 XeLaTeX。

```sh
lake build OrthogonalCycleObstructions
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-cycle-obstructions/verify.py | diff -u research/orthogonal-cycle-obstructions/verification.json -
python3 -B research/orthogonal-cycle-obstructions/verify.py --witness 7 6 > /tmp/open-orthogonality-cycle.json
python3 -B research/orthogonal-cycle-obstructions/verify.py --check-witness /tmp/open-orthogonality-cycle.json
bash scripts/build-papers.sh /tmp/math-papers
```

Lean 核驗整族圖的實三維不可實現性、平方內積恆等式，以及開鏈單步的射影單射性。有理構造在所有環長成立的證明、複數推廣和圖結構見論文。Python 逐項核驗 149 個刪邊後的整數坐標見證，另記錄其中恰好只在指定邊正交的見證數。
