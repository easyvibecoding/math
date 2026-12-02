# 零邊秩三 PSD 補全的度數四分界

[English](README.md) · [論文](paper.pdf) · [Lean 4](DegreeFourPSD.lean) · [精確重跑結果](results.json) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24746617)

矩陣對角固定為 1，指定邊的數值全是 0，非邊數值自由。最大度數至多三時，只要沒有 $K_4$ 分量，就存在秩至多三的實數半正定補全。在連通、最大團大小為三的四正則圖上，判定是否有解則是 $\exists\mathbb R$ 完全。要求秩恰為三也有同樣的困難度。

一個五頂點構件強制三個端點共用同一方向。把構件串成鏈，就能將同一頂點的邊分接出去，讓度數都至多四。再用刪除一條邊的八面體配對填補剩餘度數，而且任意兩個邊界向量都能延伸到填充圖。六頂點的八面體有解，七環補圖則是最小的四正則、無 $K_4$ 負例之一。

## 驗證

Lean 4 核對了秩三 Gram 等價、射線沿鏈傳遞、八面體填充可延伸，以及七頂點負例的不可行性。論文給出完整圖論歸約及最大度數至多三時的分類。精確重跑檢查了 378 頂點的 Gram 見證，其中 14 個填充圖的兩條接邊都接到同一個舊頂點。

從 repo 根目錄執行。需 Lean 4.19.0 與 Python 3.10 以上。

```sh
lake build DegreeFourPSD
python3 -B research/degree-four-psd/check.py | diff -u research/degree-four-psd/results.json -
```

歸約程式讀取 JSON 格式的頂點數與從 0 開始編號的邊。可將 `{"vertices":3,"edges":[[0,1],[1,2],[0,2]]}` 存為 `triangle.json`，執行下列命令，得到解答相同的連通四正則圖。

```sh
python3 -B research/degree-four-psd/reduce.py triangle.json > regular.json
```

輸出中的每條邊對應一個指定值為 0 的矩陣項，頂點則對應指定值為 1 的對角項。
