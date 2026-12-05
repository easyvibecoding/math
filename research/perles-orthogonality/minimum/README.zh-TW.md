# 三維正交圖必須用無理座標的最小點數

[English](README.md) · 繁體中文 · [論文 PDF](paper.pdf) · [Lean 4 恆等式](ForcedExtra.lean) · [Zenodo v4](https://doi.org/10.5281/zenodo.24855383)

**最小值是 13 點。** 12 個頂點以下的圖，只要能用彼此不同的實三維射線實現，就能用有理座標實現。這對只要求指定邊正交，以及還要求所有非邊不正交的忠實版本，都成立。13 點反例及其 Lean 4 證明見前一篇論文。 [前一篇論文 DOI](https://doi.org/10.5281/zenodo.24766917)

證明先剝去度數至多 2 的頂點。餘下的 71 類連通無四環核心中，41 類有忠實整數實現，1 類有邊正交的整數實現且必定多出一對正交射線，29 類包含先前已證的障礙。較小核心的 96 個單步及 648 個有順序的雙步剛性回填全部有忠實整數見證。其他插點情況由論文的有理座標延伸引理處理。

## 重跑

需要 Python 3.10 以上、nauty 2.8.8 和固定版本的障礙庫。第一個命令會讀回原庫完整檔案的 SHA-256，核對證書引用的列，再重做枚舉與整數查核。第二個命令另用逐點插入重建核心表，只將同構標記交給 `labelg`。 [Nauty 下載](https://pallini.di.uniroma1.it/) · [固定版本的 KS24 障礙庫](https://raw.githubusercontent.com/BrianLi009/KS24/88c9702/data/obstructions/libstarstar.txt)

~~~sh
python3 -B check.py --geng /path/to/geng --catalogue /path/to/libstarstar.txt |
    diff -u checked.json -
python3 -B extension_census.py /path/to/labelg | diff -u extension-census.json -
~~~

Lean 4 核驗的是例外核心在座標正規化後的強制正交關係。在安裝 Lean 4.19.0 與 Mathlib 的 math repo 根目錄，執行 `lake env lean -DwarningAsError=true /絕對路徑/ForcedExtra.lean`。下界採文字證明、精確枚舉與已發表的障礙庫。 [Li–Ganesh 證書範圍](https://arxiv.org/html/2611.35799v1#S5)
