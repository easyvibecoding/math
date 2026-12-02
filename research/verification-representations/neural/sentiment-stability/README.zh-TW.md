# 文字分類穩定性檢查器

[English](README.md) · 繁體中文 · [原始實驗資料](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24736147)

輸入一句英文影評，再指定可以替換哪些位置。檢查器會顯示原本的正面或負面分類、兩類的 logit 分數差，以及這些替換是否會讓分類翻轉。找到翻轉時，它會在核對過改動更少的所有可能後，回報最少要改幾處。

## 啟動

已裝好依賴和模型時，在 math repo 根目錄執行以下指令即可操作。

~~~bash
python3.12 -B research/verification-representations/neural/sentiment-stability/check.py
~~~

首次安裝需要 Python 3.12 和系統 curl。Ubuntu 24.04 與 Windows WSL 2 可先用 PyTorch CPU index 裝 PyTorch，再安裝其餘依賴。以下下載會核對四個檔案的 SHA-256，之後分類與搜尋都在本機進行。 [安裝細節](README.md#run-it)

~~~bash
topic=research/verification-representations/neural/sentiment-stability
python3.12 -m venv .venv/sentiment-stability
. .venv/sentiment-stability/bin/activate
if [ "$(uname -s)" = Linux ]; then
  python -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.7.1
fi
python -m pip install -r "$topic/requirements.txt"
python -B "$topic/check.py" --fetch-model
python -B "$topic/check.py"
~~~

使用在英文 SST-2 影評子集上訓練的 Tiny BERT，共 4,386,178 個參數。模型與 tokenizer 固定在 `16175109a6e476cee0c388d2aac37429ecf964dd`，以單執行緒 CPU FP32 推論。兩類同分時取負面。每句最多 64 個 token，含 BERT 的特殊 token。 [固定版本的模型卡](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/tree/16175109a6e476cee0c388d2aac37429ecf964dd)

上游微調模型卡標示 MIT，並註明使用 Google 小型 BERT 的 PyTorch 轉換版。Google 原始模型標示 Apache-2.0，SST-2 資料集卡的授權欄標示未知。本 repo 提供檢查程式與自製測例，模型由使用者從上游下載至本機快取。 [固定版微調模型](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/commit/16175109a6e476cee0c388d2aac37429ecf964dd) · [Google 模型](https://huggingface.co/google/bert_uncased_L-2_H-128_A-2) · [SST-2](https://huggingface.co/datasets/stanfordnlp/sst2)

## 三種結果

| 選單 | 命令列參數 | 實際結果 |
|---|---|---|
| 1 | `--demo stable` | 27 種組合全部維持正面。 |
| 2 | `--demo flip` | “The movie was good and fun.” 變成 “The movie was uneven and slow.”，分數差從正面 3.867409 變成負面 3.300670。原句和兩種單點替換都保持正面，因此最少要改兩處。 |
| 3 | `--demo unknown` | 同一題只給一次替換句推論預算，核對 2／4 種，回報未判定。 |

選單 4 可輸入自己的句子。位置按原句空白分段編號，黏在字尾的標點屬於同一位置。輸入 `4=uneven|dull` 可在第 4 個位置允許這兩種替換，也可保留原文。用空白行結束。覆蓋數包含原句，按選項的組合計算。每個位置可以換成含空白的片語，仍算改一處。結論限於你列出的字串和這個固定模型。

程式也接受 JSON，使用 `--case 檔案路徑 --json`。同一位置的選項要放在同一個陣列，重複欄位會報錯。預算以實際需要推論的替換代表計算，原句另算。預設預算是 128，可用 `--budget all` 取消上限。找到最少改動的翻轉時，搜尋就能停止。用 `--method exhaustive` 可關閉大小寫合併。 [JSON 範例](README.md#three-demos)

## 哪種情況可以省算

批次窮舉先查改一處，再查改兩處，依此類推。連續碰到只能大小寫互換的選項時，固定 tokenizer 會讀成同樣的輸入。對只含可列印 ASCII 且沒有方括號的查詢，程式依每個位置的小寫結果分組。每組只算改動最少的一句，再把它的結果套到同組所有選項。遇到其他字元或沒有可合併的選項時，就用窮舉。

下表為 Apple M2、macOS 27.2.1、Python 3.12.8 的六次中位數，各方法溫機一次再輪替。耗時包含建立搜尋、分詞、模型推論與組裝結果，模型載入已先完成。額外的緊密批次基準會盡量填滿每個 batch，在六組查詢上的判定與固定位置的窮舉相同。

| 同一組輸入 | 緊密批次窮舉 | 本機工具自動選擇 | 窮舉／自動覆蓋 |
|---|---:|---:|---|
| 256 種小寫後仍相異 | 118.78 ms | 204.99 ms，同樣窮舉 | 256／256 種 |
| 1,296 種，刻意含大量大小寫變體 | 583.07 ms | 23.96 ms，只推論 16 句 | 皆覆蓋 1,296 種 |
| 同上，預算只推論 15 個替換代表 | 10.73 ms | 24.28 ms | 16 種／1,296 種 |

大量大小寫變體那組，比緊密批次窮舉快 **24.3 倍**。256 個輸入在小寫後仍各自不同，工具沒有省下推論，固定 batch 位置的窮舉為 204.99 ms，緊密批次基準為 118.78 ms。加速適用於 tokenizer 讀成相同輸入的選項。 [完整對照與每次計時](results.json)

## 重跑驗證

~~~bash
topic=research/verification-representations/neural/sentiment-stability
python3.12 -B -m unittest discover -s "$topic" -v
python3.12 -B "$topic/check.py" --demo flip --json
python3.12 -B "$topic/bench.py" --repeats 6 --output /tmp/sentiment-stability-results.json
~~~
