# 三維可數圖的正交實現

[English](README.md) · 繁體中文

[論文](paper.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24689088) · [Lean 4](CountableOrthogonality.lean) · [精確算術結果](verification.json)

一張無限圖的每個有限片段都放得進三維，整張圖卻放不進去，可能嗎？可以。我們構造出一張無四環的可數連通二分圖。每個有限誘導子圖都有忠實正交實現，但整張圖無法用互異的方向在三維實現。

更強的構造能把任意一棵由有限自然數序列組成的樹轉成圖。整張圖可以實現，恰好等於那棵樹有無限路徑。從座標能讀回一條路徑，也能從路徑連續地選出一套座標。即使保證每個有限片段都可實現，判斷一張可計算圖整體是否可實現仍是 $\Sigma^1_1$-complete。還有一張可計算的圖確實有忠實實現，但沒有單一程式能產生整套座標的任意精度近似。

## 證明與驗證範圍

- Lean 證明可數射影平面圖可實現當且僅當其座標域可嵌入實數、樹的無限路徑等價於實數符號條件有解，並用超實數的可數子域完整驗證緊緻性反例。
- 手稿證明從樹到圖的一致可計算歸約、分析階層完備性，以及實現空間與路徑空間之間互相對應的連續映射。構造使用無限度數的射影平面關聯圖。
- Python 用精確分數檢查 4,368 組前綴及 346 個有限平方門檻，也測試正係數很小時需要加大的權重。

## 重現

從儲存庫根目錄執行。需要專案指定的 Lean 工具鏈與 Python 3.10 以上版本，同一套指令適用於 Ubuntu 24.04、macOS 與 WSL 2。

```sh
lake build CountableOrthogonality
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/countable-orthogonality/verify_tree_signs.py | diff -u research/countable-orthogonality/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

結果檔在 macOS 27.2.1 的 arm64 環境產生，測試採固定枚舉。論文使用 XeLaTeX 與支援中文的字型編譯。

許嘉銓 Chia Chuan Hsu 與 GPT-6.2 Sol · v1，2026 年 11 月 30 日
