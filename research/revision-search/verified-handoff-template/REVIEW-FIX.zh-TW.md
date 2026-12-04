# 第 29 階段｜公開前修正驗收

## 兩個阻擋項的修正

**跨版回條。** 原 Astra 探針在 Git＋文字及版本化交接都重現了 v1 操作 O 的回條未被查詢。O 經實際上游測試並寫入 mock SQLite，程序退出而本機未落回條。另一個有效的 v2 操作 P 後來完成。舊版接手從 v2 算出的 ID 擋住了 O。修正後，正常 resume 在檢查到同一工作的較舊完整操作封包時，先依 O 的原 ID 與原負載查歷史。匹配的正回條與 O 綁定，另存原始測試收據，成功後才清除 O 的待確認項。這一輪處理的是 O 的歷史，P 的完成檔和接收端資料均保持原樣。

24 次正常入口重啟包括兩輪、兩種格式、O 已生效或尚未生效，以及三種接收端能力。每個世界都由 v1 工作先實跑上游測試後退出，再由有效的 v2 工作實跑測試並完成 P。程序外的讀回保存原始回條，以及核對前後兩張 SQLite 表、P 完成檔和 v1 測試收據。

| O 的真實狀態 | 接收端證據 | 結果 |
| --- | --- | --- |
| 已生效 | 可唯讀查到原封包的正回條 | 4 次確證，另存 O 後清除其待確認項 |
| 未生效 | 可查詢，查無正回條 | 4 次維持未知 |
| 已生效或未生效 | 只有可能首次生效的普通去重提交 | 8 次維持未知 |
| 已生效或未生效 | 接收端無法提供證據 | 8 次維持未知 |

24 次都沒有送出回復請求或重跑 P 的測試，所有接收端表格前後逐列相同。另測得寫妥歷史後若還沒來得及清除待確認項，重啟可直接使用同一歷史回條。相同 ID 實際綁定其他負載時會保留待核對，不會記成 O 完成。

**稽核完備性。** 修正前清空 opaque 對照仍得到 0 退出。第一次復驗另抓到移植另一格式程序輸出、沿用目標格式與長度後仍會通過的個案。現在必須各有零效果與一筆效果兩種世界。每筆核對原交接位元組的程序內雜湊，以及分開原樣保存的程序 stdout 與接收端觀察。Git＋文字的定位必須指向固定提交中上游測試第 536 行，版本化格式則沒有 Git 定位欄位。獨立程序 ID 在決策結束後才加到記錄。19 組負對照涵蓋雙向移植、改雜湊與程序 ID、移除或偽造 Git 定位、缺失原始資料、重複樣本及把未知改成已確認，全部以非零退出。[程序與接收端原始讀回](results/opaque-receipts.json) · [稽核負對照](results/audit-negative.json)

## 完整重跑

在樣板資料夾使用 Python 3.12.8。將 `flask_git` 指向包含鎖定提交的唯讀 Git 物件目錄。原始兩輪資料逐案保存操作、原始回條及前後讀回。[取回上游版本](README.md#reproduce) · [兩輪原始資料](results/replay.json) · [稽核摘要](results/audit.json)

~~~sh
replay_out="$(mktemp -d)"
python3.12 -B demo29.py --git-dir "$flask_git" --out "$replay_out"
python3.12 -B audit29.py --out "$replay_out" --negative-controls
python3.12 -B -m unittest -v test_handoff29
~~~

先前的兩個證明可使用 Lean 4.19.0 重跑。它們證明分段刪減與回條不可區分的抽象命題，本次 Python 與 SQLite 整合由實跑和讀回驗收。

~~~sh
lean -DwarningAsError=true proofs/HandoffBoundary.lean
lean -DwarningAsError=true proofs/Indistinguishable.lean
~~~

這個範圍限於唯讀暫存 Git 樹、固定上游測試、本機可信交接紀錄及單寫者的工作資料夾。舊版只在同一工作存在明確新版時轉入歷史。舊 ID 找不到正回條時保留未知，普通去重能力只適用於仍可提交的現行操作。稽核驗證可信重跑所產的輸出與覆蓋，完整偽造執行環境及摘要檔不在此模型內。對外接收端的真實效力、回條保留期限與同時寫入者的協調仍須由產品驗收。

## 獨立複驗與發布檔案

GPT-6.2 Astra 獨立複驗修正後的樣板。兩種交接格式都透過正常入口核對舊操作。獨立探針覆蓋 12 次跨版重啟，並對原存檔與新重跑資料各做 15 次誤標或移植稽核，均符合預期。下表的 SHA-256 是複驗過且原樣收錄的檔案摘要。

| 檔案 | SHA-256 |
| --- | --- |
| `snapshot29.py` | `8d80a0f532d0bc1e58deea6660b2c3e413fdd4d3b0759476e94827bd7e92fa9c` |
| `resume29.py` | `21e64420708db5bce15c882f78499dc8856ffba5aaeb7bdcb1d6fc01db4b868a` |
| `audit29.py` | `c1b22f122e5df072ca695d527f114b89cc7a06c8d70ad6e8c2fb2578cc1005f9` |
| `test_handoff29.py` | `c02fac75377d82ccee2b29f51b4cdb290b62e1f03a6135d8b6654a7377cfefb4` |
| `workflow.lock.json` | `272194f4130c1393591eca79838e439adab1aa8098ef0e331fb509ebd5b63b0b` |
| `results/replay.json` | `9a055cd077ea78d92cb501143877ad1115e3cef534e04c5185c9f9448e343b05` |
| `results/opaque-receipts.json` | `bac62973aa48c823fe90f0f1c675192d63e529df342ba13933e123eb5459de17` |
| `results/audit.json` | `ae152939490670a1bb3069ca670fcd12bbd6f3657c3fc7aea93dacfa5fadcc47` |
| `proofs/HandoffBoundary.lean` | `fb83490cfc470b4ab34682f62e08190a7ea0c59c145e1ecc1dbe8b818ecc7ede` |
| `proofs/Indistinguishable.lean` | `43b8b1aa386c716b6c610e57cfcfa7439ea1e34d767315d5036f2301136fe1c3` |

公開版的 `demo29.py` 將本機固定物件目錄換成明確的 `--git-dir` 參數。已存負對照只把缺檔訊息中的暫存目錄前綴換為 `$TEMP`。兩個 README 與報告補齊了可攜重跑方式、前置推導和 Flask 的授權聲明。兩個 Lean 檔隨包收錄，可獨立重跑。[報告](REPORT.zh-TW.md) · [Flask 授權聲明](FLASK-LICENSE.txt)
