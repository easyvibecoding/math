# 秩四整合與驗收案例

[English](README.md) · 繁體中文 · [通用流程](../../integration-workflow/README.zh-TW.md) · [實測紀錄](REPLAY.md)

公開鎖定版為 `9d76e0d`。主稿 PDF、辨識程式及端口證書與本機最終驗收版 `917ce9c` 逐位元相同。鎖定的是[最終論文定理 1](../three-contact-cuts/pairing-caps/paper.pdf)，也就是秩至多四、點度至多二、容許交叉和重疊的非嚴格線段表示，在精確隸屬意義下可做確定性多項式時間辨識。點與閉線段各自互異。有解時可取有理座標，但**多項式時間是判定界，不是輸出座標的位元長度界**。CLI 只輸出判定。

[候選清單](manifest.json)列出十項依賴、五個交接。[審閱鎖檔](claim-lock.json)固定命題、直接依賴、基準產物和重跑結果。

| 交接 | 下一階段可用的結論 |
| --- | --- |
| 原模型轉換 | [線序化約](../paper.tex)的 `thm:reduction` 給雙向等價，包括一般位置微擾與回到原超圖。不能把原問題換成 split-planar 或固定舊圖。 |
| 稀疏與剛性核 | [剛性群集](../laman-directions/rigidity-clusters/paper.tex)的限制構件可接回。[Laman 迴路與稀疏判準](../laman-directions/circuit-construction/paper.tex)處理稀疏岸；剩下的密核為四正則或恰有兩條三度線。 |
| 高割 | [六割分類](../laman-directions/low-private-trail/paper.tex)、單接點刪除與兩條三度線推論各有割界。不能把特定補邊正例當成沒有前提的可行性。 |
| 低割接合 | [小割分解](../three-contact-cuts/paper.tex)和[主稿](../three-contact-cuts/pairing-caps/paper.tex)處理剝除、分割及四割接合。四、五線岸的有理端口證書是有限底例，不是一般接合證明。 |
| 合稿與時間界 | 主稿逐個接齊分支。遞迴走互不交疊的兩岸或更小的載體，割搜尋與終端判定皆為多項式。`PairingCaps.lean` 只核對局部割奇偶性與分母正值，不是整份分類或時間界的形式化。 |

## 從 Repo 根目錄重跑

~~~sh
case_dir=research/rank-four-segment-orders/integration
caps=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json"
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json" --full
python3 -B scripts/test-research-integration.py

python3 -B "$caps/recognize.py" "$case_dir/fixtures/four-cut-positive.json"
python3 -B "$caps/recognize.py" "$case_dir/fixtures/seven-lines-negative.json"
~~~

正、負例都經原程式的 `vertex_count`／`edges` 超圖入口，沒有用 `--carrier` 代替。正例用既有 `recognition_replay.py` 的 `cut_four_repeated` 編碼。負例用同一編碼處理已審的[七線載體](../laman-directions/low-private-trail/results.json)，得到 28 點及 14 條秩四線段。28 條 GF(2) 線性比較相容，但[獨立符號重播](../laman-directions/two-closed-separation/pdf-review-seven-lines.py)核對三步 Grassmann–Plücker 推論後得到矛盾。透過雙向化約，排除的是原模型自由重畫，不只是某份固定圖或數值搜尋。

完整入口重用既有 Python 驗收，包括精確判定、端口證書、獨立射線與實作核對。[原有重跑說明](../three-contact-cuts/pairing-caps/README.zh-TW.md)仍是 Lean 與 PDF 編譯入口。[實測紀錄](REPLAY.md)列出環境、真實耗時及伴隨證書的命令。
