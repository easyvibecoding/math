# 同機低負載效能重測

[English](README.md) · 繁體中文 · [CPU 負載和編譯紀錄](load.json) · [比較摘要](summary.json)

2026 年 12 月 2 日在同一台 Apple M2 Mac 逐項執行。沿用原資料、種子、模型版本及求解器設定。數值程式的 OpenBLAS、OpenMP 與 Accelerate 限制為單執行緒。編譯、模型載入和前處理各自記錄。

每次開始前需連續兩個一秒樣本達到 85% CPU 閒置，也保留執行後的兩個樣本。若結束後連續兩個樣本都低於 80% 閒置，就保留該輪並重測整項。中位數取採用輪的所有計時，MAD 是到中位數之絕對差的中位數。比較方法先溫機，再以交錯或循環順序量測。

| 實驗 | 原始紀錄 |
|---|---|
| 神經活化門檻 | [直接展開、區間傳播、分區](../verification-representations/neural/results.json) |
| 耦合 attention | [圖證書、共享 Taylor 與獨立區間](../verification-representations/neural/coupled-attention/results.json) |
| 二次成長的唯一最小值 | [自適應細分和均勻網格](../verification-representations/neural/coupled-attention/minimum/results.json) |
| 週期電路 | [選點 FFT、全場 FFT、SuperLU、精確核對](../verification-representations/fourier/benchmark-results.json) |
| Craig 自由譜隙 | [區間掃點、浮點對照、個別前處理](../verification-representations/craig/timing-replay.json) |
| 文字分類穩定性 | [同一候選集合的三種查法](../verification-representations/neural/sentiment-stability/results.json) |
| 版本間的精確編輯距離 | [CPython](../certified-edit-distance/cpython-results.json) · [SQLite](../certified-edit-distance/sqlite-results.json) |
| 依賴圖循環 | [三種基準與可選邊索引](../dependency-cycles/results.json) |
| 最小生成森林 | [三種基準與權重區間分類](../range-spanning-forest/results.json) |

舊數據保留在重測前的提交，同一檔案路徑可以互相比對。 [重測前版本](https://github.com/easyvibecoding/math/tree/0d09c26a98c2d3d6aebe3422797b1fab7cfb0178)

活化門檻和 Craig 掃點沿用舊紀錄的 Python 3.15.2。先用 Python 3.12.8 得到的兩次測量另列為版本探測。 [版本探測原始資料](version-probes.json)

48×48 網格改 256 條邊時，選點 FFT 的中位數由較慢變為較快，和全場 FFT 相差 49 微秒，仍小於兩法各自的 MAD。這組兩法都快於 SuperLU。編輯距離中兩批沒有候選切點的資料各有一次方向相反的快慢跨越，全部六個檔案的完整批次仍由切點法領先。 [週期電路原始數據](../verification-representations/fourier/benchmark-results.json) · [編輯距離原始數據](../certified-edit-distance/README.zh-TW.md)

重跑時，把等待與記錄指令加在各題重現命令之前。

~~~bash
python3.12 -B scripts/measure-benchmark.py --label experiment --receipt /tmp/cpu-load.json -- command arguments
~~~
