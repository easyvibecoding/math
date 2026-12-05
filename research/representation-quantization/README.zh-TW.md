# 降低 Tiny BERT 隱藏表徵精度，何時會碰撞？

[English](README.md) · 繁體中文 · [Zenodo v1](https://doi.org/10.5281/zenodo.24854231)

固定同一個已訓練的 438.6 萬參數 Tiny BERT、同一批 908 筆測試，以及每條路線的標準化方式和量化範圍。每一檔只改隱藏表徵的位元數。原生 128 維、PCA 壓成 4 維及壓成 2 維是三條各自固定的實驗。[圖文工作稿](note.pdf)

| 表徵 | 從 16 bits 往下掃，首次新增異標籤碰撞 | 首次碰撞的混合格 | 首次碰撞的必錯筆數 |
| --- | ---: | ---: | ---: |
| 原生 128 維 | **1 bit** | 2 | 2 |
| 固定 PCA 4 維 | **5 bits** | 10 | 10 |
| 固定 PCA 2 維 | **10 bits** | 3 | 3 |

同一個量化碼只能讀出一個標籤，所以每格至少會錯少數類的筆數。把各格的少數類相加，就是這批資料的精確錯誤下限。PCA 2 維的兩筆 Amazon 句子在 11 bits 分別得到 \((1104,1235)\) 和 \((1105,1234)\)，降至 10 bits 就一起成為 \((552,617)\)。兩筆 token 序列不同。 [Lean 下限與合併定理](CollisionFloor.lean)

| 精度 | 碰撞下限 | 仿射讀出固定 → 重訓 | 斜率受限非線性讀出固定 → 重訓 |
| --- | ---: | ---: | ---: |
| 原生 2 bits | 0 | 178 → 172 | 182 → 171 |
| 原生 1 bit | 2 | 181 → 178 | 186 → 178 |
| PCA 4 維 5 bits | 10 | 179 → 180 | 184 → 181 |
| PCA 2 維 3 bits | 186 | 186 → 186 | 186 → 186 |
| PCA 2 維 2 bits | 186 | 186 → 186 | 205 → 186 |

數字為 908 筆中的錯誤數。原生 2 bits 時，重訓仿射讀出淨救回 **6 筆**，重訓非線性讀出淨救回 **11 筆**，各自相對於自己的固定讀出。兩種重訓讀出只差 1 筆。PCA 2 維降到 3 bits，兩者都已碰到 **186/908，約 20.48%** 的下限。下限隨量化格合併而不下降，實際讀出的錯誤數可以上下波動。原始預訓練分類頭在未量化原生表徵錯 192 筆，原生 1 bit 錯 188 筆。[原始結果](results.json) · [逐筆群組與預測](audit.json) · [錯誤率與距離圖](quantization-figure.pdf)

### 控制與範圍

資料來自 UCI 的 Amazon、IMDb、Yelp，共 3,000 句。相同 token 序列不跨分割，訓練 1,528 筆、驗證 564 筆、測試 908 筆。PCA 與標準化只用訓練資料。原生浮點、裁切後浮點與 1–16 bits 使用同一份測試。固定 \([-3,3]\) 裁切範圍後，逐級合併量化格。完整位元掃描的兩個 PCA 臨界值只適用於這兩條固定壓縮路線。

兩種讀出都有全域分數斜率上限 6、相同的平方損失與正則化。非線性讀出加上固定 Gaussian 基底。固定讀出以裁切後的浮點表徵訓練一次，重訓讀出只用各精度下的同一批訓練資料。測試標籤只用於評分與計算數學下限。這裡量的是軟體中的表徵量化，數字描述這個模型與固定樣本。[模型卡](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/blob/main/README.md) · [UCI 資料及授權](https://doi.org/10.24432/C57604)

### 重跑

在 repo 根目錄執行。若需要隔離環境與依賴安裝方式，見[英文完整步驟](README.md)。以下假設目前的 Python 3.12 已安裝 `requirements.txt`。

```sh
topic=research/representation-quantization
work=$(mktemp -d)
python3.12 -B "$topic/extract_features.py" --fetch \
  --dataset "$work/sentiment.zip" --model-dir "$work/model" --output "$work/encoded.npz"
python3.12 -B "$topic/run_experiment.py" --features "$work/encoded.npz" \
  --output "$work/results.json" --audit "$work/audit.json"
python3 -B "$topic/check_audit.py" "$work/results.json" "$work/audit.json"
```

只重算保存好的碰撞數、錯誤下限、見證碼和各頭預測時，用 Python 標準函式庫即可。見證碼會從儲存的精確座標重算。從模型重跑可另核對這些座標和分組的來源。

```sh
python3 -B research/representation-quantization/check_audit.py \
  research/representation-quantization/results.json \
  research/representation-quantization/audit.json
```

### 跨論文證明鏈

[主張索引](../claim-index.json)登錄兩項 Lean 定理，分別核對混合標籤的錯誤下限，以及合併量化格後下限不會下降。Tiny BERT 的實測數字由保存的資料重算。[稽核指令](../claim-index.md)

另一個合成例直接重用 ReLU 第二版的首次截斷引理。在 $0\le r\le 3/2$ 時，輸入區間 $[1-r,1+r]$ 內有零點，恰好發生在 $r\ge1$。有理數證書核對 $r=99/100$ 時無解，以及 $r=1$ 時 $u=0$ 的見證。[ReLU 第二版 DOI](https://doi.org/10.5281/zenodo.24747196) · [Lean 證明](SyntheticAxis.lean) · [精確證書](synthetic-certificates.json)

[論文第 2 頁定理 1](note.pdf#page=2) 給出每個粗碼新增的必錯數，並證明只有合併到正、負兩種嚴格票差時才會增加。Lean 核對下界、可達性與粗化的弱單調性。
