# 給版本間的精確編輯距離找安全切點

[English](README.md) · 繁體中文 · [論文 PDF](paper.pdf) · [Lean 4](CertifiedEditDistance.lean) · [Zenodo DOI](https://doi.org/10.5281/zenodo.24855300)

兩份很長的文字只有幾處改動時，可以把遠隔的改動分開求解。關鍵是先證明最短的編輯路徑能經過切點。直接以相同文字當切點，在重複字串上會算錯。本題以可核對的字節比對找切點，算的是替換、插入、刪除各成本一的 Levenshtein 距離。

## 切點何時安全

輸入有一份已核對的編輯區間，標出兩版本之間的相同片段。分別求每個改動區間的距離並加總，得到全檔距離的上界 \(U\)。若編輯路徑目前已讀了 \(i,j\) 個位元組，令 \(d=j-i\)，並令 \(\Delta=|B|-|A|\)。任何總成本至多 \(U\) 的路徑均滿足
\[
  |d|+|\Delta-d|\le U.
\]
原因是路徑前段至少要調整長度差 \(d\)，後段至少要調整剩餘的長度差 \(\Delta-d\)。

在某一段相同文字中，挑互不重疊的八位元組片段。逐片比較在上述偏移範圍內的所有可能起點。一片只有在**唯一相同的起點正好是已知對齊的位置**時才通過檢查。這個檢查直接比較位元組。

**命題。** 同一段相同文字裡，若有 \(U+1\) 片互不重疊、通過檢查的片段，這段相同文字內的任意已對齊位置都可用來分開算兩側的精確距離。

一個編輯操作最多破壞一片。插入只有發生在片段內部時，才會打斷連續配對。成本至多 \(U\) 的最短路徑因而至少完整匹配其中一片。由唯一性，它必經這段相同文字的已知對齊線。切點沿同一段相同文字移動時，左側兩字串只會一起增減相同字尾，右側只會一起增減相同字首。共同字首和字尾可從精確 Levenshtein 距離去除，兩側距離都保持相同。因此一次強制相遇就能證明整段的切點。若多段各自取得證明，同一條最短路徑會依序經過這些段，距離可按組加總。

共同字首的等式也可從編輯遞迴直接看出。兩邊首字元相同時，第一步可免費匹配它。替代的插入、刪除各多付一，再由距離的三角不等式，兩者都不可能比免費匹配後更低。反轉字串即得共同字尾的情形。

週期字串提供反例。兩版本都等於 `ab` 重複 150 次，但編輯紀錄也可寫成刪掉前兩個位元組，再在最後插回同樣兩個位元組。強制經過這條偏移二的粗對齊線，成本至少是 4，實際距離為 0。本方法在這個測例找不到唯一片段，便交由完整距離演算法處理。

## 實作和比較

先算各改動區間的距離和上界，將沒有通過證明的相鄰區間保留在同一組。每組外側相同文字可直接去除，測試程式用 RapidFuzz 計算組內距離。若有大量重複內容，證明所花的位元組比對成本可能高於省下的時間。單次證明最壞會檢查區間長度乘以偏移寬度數量級的起點。

序列比對已有種子式的精確 A* 搜尋與字串比對引擎。這裡以**已存在的版本對齊**產生可證明的拆分點，之後可沿用原距離引擎。 [A*PA 的精確種子比對](https://doi.org/10.1093/bioinformatics/btae032) · [Edlib](https://github.com/Martinsos/edlib) · [RapidFuzz C++](https://github.com/rapidfuzz/rapidfuzz-cpp)

比較四個基準，分別為 Edlib、RapidFuzz 的全檔求解，以及兩者在知道同一個上界且把外側相同文字裁掉後的單次求解。提供給基準的上界已算好。新方法的時間則包含上界計算、切點驗證和各組距離。資料用 CPython 與 SQLite 的固定 Git first-parent 歷史。每檔取最近 40 個版本，測所有非相同且落在預先指定改動量範圍的相鄰版本對。上限是區間的 16,000 個位元組與距離上界 2,400。依照片段長度和 \(U\) 是否允許驗證，另分為「可能有切點」和「沒有候選片段」兩組。這個分組不看實測速度或求解結果。

## 實測

221 組版本對全部和四個基準算出相同距離。下表用各檔的全部合格版本對，報五輪批次時間的中位數。基準欄取每個檔案的四個基準中最快的中位數。

| 檔案 | 版本對 | 有安全切點 | 快速基準 | 驗證切點後 | 加速 |
|---|---:|---:|---:|---:|---:|
| CPython `configure` | 33 | 12 | 138.17 ms | 34.56 ms | 4.00 倍 |
| CPython `Python/bytecodes.c` | 36 | 8 | 33.96 ms | 8.52 ms | 3.98 倍 |
| CPython `Objects/unicodeobject.c` | 37 | 13 | 77.17 ms | 26.73 ms | 2.89 倍 |
| SQLite `src/vdbe.c` | 38 | 10 | 19.61 ms | 4.48 ms | 4.37 倍 |
| SQLite `src/select.c` | 38 | 11 | 66.83 ms | 18.22 ms | 3.67 倍 |
| SQLite `src/where.c` | 39 | 8 | 19.52 ms | 11.79 ms | 1.66 倍 |

可能有切點的批次快 1.90–5.57 倍。沒有候選片段的批次表現接近最快基準，為 0.76–1.10 倍。逐對透過 Git 產生並核對編輯區間每檔約耗 564–738 毫秒，遠高於新方法在單輪距離比較省下的時間。因此，實測收益以編輯紀錄已可用的場合為主，例如本來就有 patch 的版本工具。Git 讀取舊版本的時間在所有方法之外，結果檔另記錄 patch 驗證時間。小型驗證用傳統動態規劃核對 501 個案例，共 250 個案例實際找到切點。 [CPython 量測](cpython-results.json) · [SQLite 量測](sqlite-results.json)

## 重跑

Lean 核對偏移界、完整區塊的計數，以及從唯一對齊與等值區段前提導出的切點公式。論文在單位成本編輯模型中證明這些前提，程式則和動態規劃及兩個距離套件對照。從 repo 根目錄執行 `lake build CertifiedEditDistance`。

從此資料夾執行。兩個函式庫用同一份 C++20 工具鏈編譯，資料指向固定 Git 版本。

```sh
build="$(mktemp -d)"
git clone https://github.com/Martinsos/edlib.git "$build/edlib"
git -C "$build/edlib" checkout --detach 0ddc23ea06abd95ab6227442acb4c27bd7607b68
git clone https://github.com/rapidfuzz/rapidfuzz-cpp.git "$build/rapidfuzz"
git -C "$build/rapidfuzz" checkout --detach 194bcb34134a96e831e7eda2d6400e50c4390e46

"${CXX:-c++}" -std=c++20 -O3 -fPIC -shared -I"$build/rapidfuzz" -I"$build/edlib/edlib/include" \
  distance.cpp "$build/edlib/edlib/src/edlib.cpp" -o "$build/distance.so"
python3 -B benchmark.py --library "$build/distance.so"

git init -q "$build/cpython"
git -C "$build/cpython" remote add origin https://github.com/python/cpython.git
git -C "$build/cpython" fetch --depth=6000 origin a32f37ed99a37d188897b6071020007ec91cdb29
python3 -B benchmark.py --library "$build/distance.so" \
  --repo "$build/cpython" --ref FETCH_HEAD --limit 40 \
  --paths configure Python/bytecodes.c Objects/unicodeobject.c

git init -q "$build/sqlite"
git -C "$build/sqlite" remote add origin https://github.com/sqlite/sqlite.git
git -C "$build/sqlite" fetch --depth=1000 origin b50e52db7f4868c376e276b06f63f30627cbdc21
python3 -B benchmark.py --library "$build/distance.so" \
  --repo "$build/sqlite" --ref FETCH_HEAD --limit 40 --paths src/vdbe.c src/select.c src/where.c
```
