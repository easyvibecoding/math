# 兩次 LayerNorm 後的精確修改門檻

[English](README.md) · 繁體中文 · [Zenodo 版本 DOI](https://doi.org/10.5281/zenodo.24756690)

[前一輪雙頭 attention](../../six-track-screening-2026-12-03/transformer-stability/README.zh-TW.md)
接上第二組殘差混合與第二次 LayerNorm。只修改第二次正規化前的一個座標時，
嚴格保持原勝出類別的確切門檻落在 \(0.21068\) 與 \(0.21069\) 之間。
等於門檻會在 \(t=1,a=2\) 打平，任何更大的修改都讓同一輸入翻轉。
[推導工作稿](note.pdf) · [Lean 4 證明](TwoNormalizations.lean)

修改量若介於 0 和 \(1/5\)，原類別對兩個競爭類別的最終分差都大於
\(1/78\)。這依靠分子與第一次正規化分母共用同一個輸入。若先分開求兩者
的精確區間，再任意搭配，會把不同輸入的端點組成假反例。
修改量 \(11/50\) 則確實使原類別落敗。[精確證書](results.json) ·
[英文推導與重跑](README.md)
