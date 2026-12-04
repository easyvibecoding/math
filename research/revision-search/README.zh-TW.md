# 用編輯區間更新多關鍵詞搜尋

[English](README.md) · 繁體中文

本輪第一題。版本差異通常只改少量文字。固定一組關鍵詞時，搜尋器可以沿用上一版的精確次數，只更新受影響的區域。每個字串都可在同一位置重疊計數。

[英文論文 PDF](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4 證明](RevisionSearch.lean)

[中斷後接手樣板](verified-handoff-template/README.zh-TW.md) 用公開 Flask 維護任務重播接手過程，核對保存的測試收據與操作回條是否仍適用。

Lean 證明合併編輯區間、補邊、批次計數與回退全掃描的結果等於完整重掃，也給出補邊不足時的反例。Git 差異解析與 C++ 掃描器由原生測試另外核對。

## 精確更新的理由

設最長關鍵詞長度為 $L$，兩版檔案之間有成對的編輯區間，且中間未編輯部分的位元組完全相等。先合併未編輯間隔小於 $2(L-1)$ 的相鄰編輯區間。對合併後每一段，在兩版中加回左右各至多 $L-1$ 個相同的位元組。這些搜尋區間彼此不重疊。

從舊總數扣除完整落在舊區間的搜尋結果，再加上完整落在新區間的結果。任何可能被改變、或跨過插入切點的匹配，長度至多 $L$，所以完整落在上述區間。其餘匹配位於共同文字，包含跨越區間外緣的匹配。左右邊緣由未修改的文字對應，因此其次數不變。空區間可表示純插入或純刪除。若新舊區間合起來已大於新版長度，直接重新搜尋新版。

這個補邊長度對此掃描法是緊的。對長度 $L\ge2$ 的樣式 `a` 重複 $L$ 次，以及一份恰好等於它的舊文字，改掉最後一個位元組時，左邊只補 $L-2$ 個位元組就會漏掉舊版唯一的一次匹配。改掉第一個位元組可得到右邊的對稱例子。

令 $k$ 為輸入的有序編輯區間數，$W$ 為合併後兩版實際掃描的總位元組數，$M_W$ 為其中回報的匹配數。給定合法的編輯紀錄，使用預建 Aho–Corasick 自動機的更新成本是 $O(k+W+M_W)$，輸出完整計數向量再付出關鍵詞數量的時間。Git 的差異轉換與位元組對齊檢查列在獨立的前處理計時。

## 比較方式

兩個完整搜尋基準使用同一 C++ 原生程式庫，一個對整個版本使用 Aho–Corasick，一個用標準字串搜尋逐個找關鍵詞。所有方法都在同一批已讀入的 Git blob 上返回完全相同的重疊計數，並重用已看過的 Git blob 結果。48 個程式稽核用的文字樣式之外，另以單一 `return ` 量較輕的搜尋工作量。

驗證器先跑 400 組插入、刪除、替換和重疊匹配的差分測試，使用窮舉作為對照。再逐版核對 SQLite 與 CPython 的六個真實檔案。Git 使用 first-parent 的版本線，前處理以同一批次取出補丁並驗證所有未編輯片段的位元組。

## 實測

| 版本歷史 | 檔案 | 版本樣本合計 | 48 個關鍵詞的加速 | 單一關鍵詞的加速 |
|---|---:|---:|---:|---:|
| SQLite | 3 | 196 | 35.0–42.5 倍 | 8.2–10.4 倍 |
| CPython | 3 | 217 | 24.1–35.7 倍 | 5.0–6.9 倍 |

每個數字以九輪整段歷史的時間中位數比較最快的完整搜尋。48 個關鍵詞時，增量版本只掃約 1.40–3.40% 的原位元組。取得 Git 編輯紀錄與核對位元組另花 103–254 毫秒。六個檔案由 Git 臨時產生差異時，這筆花費均高於單輪節省的搜尋時間。因此這項加速的使用條件是上游已提供編輯紀錄，或同一份紀錄能重用。

[SQLite 原始結果](sqlite-results.json) · [CPython 原始結果](cpython-results.json)

動態文字的匹配維護已有研究，例如固定模式下的單字元替換，以及支援分割、拼接的動態文字索引。本題驗證任意長度編輯批次的補邊計數，並量出既有掃描器接上版本紀錄後的成本。 [Aho 與 Corasick](https://doi.org/10.1145/360825.360855) · [固定模式與動態文字](https://doi.org/10.1145/1240233.1240242) · [動態文字的分割與拼接](https://cs.au.dk/~gerth/papers/soda00.pdf)

## 重跑

從本資料夾執行。需要 C++20 編譯器與 Python 3.12。搜尋器只需 Python 標準函式庫與 C++20。Git 提交固定輸入版本，原始檔從各自的公開 Repo 取用。

```sh
search_build="$(mktemp -d)"
"${CXX:-c++}" -std=c++20 -O3 -fPIC -shared matcher.cpp -o "$search_build/literal.so"
python3.12 -B benchmark.py --library "$search_build/literal.so"

git init -q "$search_build/sqlite"
git -C "$search_build/sqlite" remote add origin https://github.com/sqlite/sqlite.git
git -C "$search_build/sqlite" fetch --depth=1000 origin b50e52db7f4868c376e276b06f63f30627cbdc21
python3.12 -B benchmark.py --library "$search_build/literal.so" \
  --repo "$search_build/sqlite" --ref FETCH_HEAD --paths src/vdbe.c src/select.c src/where.c

git init -q "$search_build/cpython"
git -C "$search_build/cpython" remote add origin https://github.com/python/cpython.git
git -C "$search_build/cpython" fetch --depth=6000 origin a32f37ed99a37d188897b6071020007ec91cdb29
python3.12 -B benchmark.py --library "$search_build/literal.so" \
  --repo "$search_build/cpython" --ref FETCH_HEAD \
  --paths Python/bytecodes.c Objects/unicodeobject.c Lib/test/test_typing.py
```

## Zenodo DOI

- Exact Multi-Literal Counts Across Text Revisions · [10.5281/zenodo.24682636](https://doi.org/10.5281/zenodo.24682636)
