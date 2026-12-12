# 完全二分圖 K(4,n) 的單一衝突著色數

[English](README.md) · 繁體中文 · [預印本](paper.pdf) · [LaTeX 手稿](paper.tex) · [審閱紀錄](review.md) · [Zenodo v1](https://doi.org/10.5281/zenodo.25116874)

**右側至少要有 17 個頂點，才可能讓三色無解。** [Casselgren 與 Eriksson 推論 3.4 後列出的 14 個未知值](https://arxiv.org/pdf/2509.13913v1#page=8) 中，n = 5–16 的答案是 3，n = 17–18 的答案是 4。對所有 n ≥ 4，色數在 17 和 256 分別升到 4 和 5。

[證書](witness.txt) 每行代表一個右點，兩串數字 a、b 的第 i 位給出第 i 條邊禁止的顏色配對。右點若要封死一種左側選擇，匹配 a 的位置必須涵蓋 b 的三種顏色。因此每行最多封死五種，16 行最多擋住 80 種。論文表 1 用 17 行逐格擋住全部 81 種。

[Lean 4.19.0](K4nConflict.lean) 的 `K4nConflict.threshold` 證明定理 1，涵蓋所有自然數 n，包含零。命題量化每個右點的任意禁配對，要求左右兩側同時有合法選擇。推論 2 的其他色數由手稿證明。另兩種列表著色參數的比較引用原文推論 3.3。

## 重跑

在 Ubuntu 24.04 或 macOS 使用專案指定的 Lake 工具鏈、Python 3.10 以上與 XeLaTeX。Windows 用 WSL 2。從專案根目錄執行以下指令。

```sh
lake build K4nConflict
bash scripts/build-papers.sh /tmp/k4n-papers research/k4n-single-conflict/paper.tex
cd research/k4n-single-conflict
python3 -B reproduce.py | diff -u output.txt -
```

[驗算程式](reproduce.py) 枚舉 6,561 種行，核對手稿表格、Lean 和搜尋末筆結果。[輸出](output.txt) 顯示 77 種被擋一次，4 種被擋兩次。請保留 Python 斷言。

[搜尋](search.cpp) 使用 MT19937 種子 123，最多 5,000 輪，每輪 50,000 步。[紀錄](search-output.txt) 每行先列漏掉的字數，再列 17 個編號。編號除以六，商以三進位低位在前表示中心，餘數指定可變位置 01、02、12、03、13、23。浮點運算可能改變路徑，驗證定理無須再搜尋。[英文版](README.md) 附搜尋指令。

本次環境為 Apple M2、macOS 27.2.1、Apple clang 21.0.0 及 Python 3.15.2。研究源自 vibe-research 的 k4n-single-conflict C001–C003，本目錄已收齊驗證所需材料。
