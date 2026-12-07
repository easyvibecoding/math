# 多階段研究整合

[English](README.md) · 繁體中文 · [秩四案例](../rank-four-segment-orders/integration/README.zh-TW.md)

書面引理、有限證書和辨識程式分幾階段完成時，用這個入口確認合稿與重跑對應同一個審閱版本。它補充[主張索引](../claim-index.md)，不改動既有索引試點，也不取代數學複審。

從 Repo 根目錄執行：

~~~sh
case_dir=research/rank-four-segment-orders/integration
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json"
python3 -B scripts/check-research-integration.py "$case_dir/manifest.json" --full
python3 -B scripts/test-research-integration.py
~~~

| 階段 | 要交付什麼 | 檢查什麼 |
| --- | --- | --- |
| 鎖定主命題 | 審閱過的 `claim-lock.json`，含完整 Git commit、定理來源、標籤與界線 | 候選命題及界線要和鎖版一致。命題從 TeX 有標籤的定理環境讀取，只正規化空白。 |
| 列出依賴 | 每個引理的直接前提、交接事項與證據範圍 | 不可缺少已鎖定的引理或依賴邊，不可循環，來源必須在基準版。 |
| 階段交接 | 版本及每階段的明確輸入、輸出 | 輸入須等於實際跨階段依賴，且已先交付。每個引理只交付一次。 |
| 合稿 | 已鎖的命題 ID 及合稿直接使用的引理 | 直接輸入不可任意變更，且所有引理都要能追溯到合稿。 |
| 同版驗收 | 主稿 PDF、獨立審閱、辨識程式、精確證書及重跑 | 重跑前後的檔案都要符合基準，審閱紀錄的 PDF SHA-256 要相符，所選命令須成功且輸出要吻合。 |

## 重用方式

1. 從[秩四清單](../rank-four-segment-orders/integration/manifest.json)和[鎖檔](../rank-four-segment-orders/integration/claim-lock.json)複製一份。選擇審閱過的本機提交，用 `baseline_paths` 固定書面依賴及重跑資料。命令不會抓取缺少的提交。尚未放在基準提交的測試輸入可在 `fixtures` 以 SHA-256 固定。
2. 把命題定位到 TeX 定理、引理、命題或推論。此版本要求標籤緊跟環境開頭，可有可選標題。審閱紀錄沿用 `Final PDF SHA-256` 後附反引號摘要的格式。鎖檔是獨立控制，不會隨候選稿自動更新。命題、依賴或證據換版應另行審閱。
3. 在每個交界寫清楚下一階段能使用哪些已證結論。證據種類分為 `paper`、`lean-local`、`exact`、`implementation` 和 `review`。有限重跑或局部 Lean 不能代替一般引理的書面證明。
4. 把既有 Python 指令列入口登錄到鎖檔。參數為固定選項或已固定的輸入檔，直接用 argv 執行，不經 shell。`core` 跑使用者入口與正反對照，`full` 加跑較完整的重現套件。可用 `--lock PATH` 比對不同候選清單和同一審閱鎖。

通過會輸出 JSON 收據，記載基準、清單、鎖檔、PDF 與程式的摘要及各重跑耗時。失敗會回傳非零狀態。這是版本與重播檢查，不是自動數學證明器或不受信任程式的沙箱。編譯及定理證明仍走各題既有驗證入口。
