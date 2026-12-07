# 秩四線段次序的接點座標與剛性

[English](README.md) · [論文](paper.pdf) · [精確結果](results.json) · [獨立審閱](REVIEW.md)

在簡單載體圖上，若每個指定交點已有一個候選水平座標，可用遞迴秩檢查找出造成阻礙的誘導子圖，或構造任意接近候選的有理直線。給定有理候選與容差，位元成本是多項式。只要容差夠小，就能保留原有嚴格的區塊分隔。

Laman 稀疏載體上的每種秩四分組都能實現。正文還處理跨件接點在每條線只占一個區塊的稀疏子圖接合、含單區塊簡單環的 Laman 迴路，以及 Laman 迴路的行列式符號證書。同一個指定次序內找到行列式異號的兩個有理候選，就能構造有理畫法。一般問題仍須從原始分組找出合適的候選座標。

精確重跑以所有誘導子集交叉驗證 120 個固定種子的輸入，並核對 26,456 組點段關聯。對照包含只查整圖會漏掉的滿秩子圖、需要兩層係數才能逼近的座標，以及二層取值抓不到行列式兩種符號的例子。Lean 4 核對座標誤差恆等式、逐座標取最小值仍保留嚴格次序，以及仿射插值的零點公式。

[有限層級與參數切片](parametric-slices/README.zh-TW.md)給出九層靜態構造、四層幾何障礙與固定維度演算法。

[剛性核分解](rigidity-clusters/README.zh-TW.md)把任意秩四分組化成互不相交的誘導剛性核，並給出合併各核有理畫法的演算法。

[短區塊環](high-connectivity-stress/README.zh-TW.md)把多組線性相依合用於高連通四正則核心。縮點補圖連通且無自環時，可以精確判斷整環接點能否綁在同一座標。直連與間接連接混合時也會出現可畫卻無法綁定的例子。

[最大度四的剛性迴路構造](circuit-construction/README.zh-TW.md)證明所有 `(2,2)` 稀疏載體的合法分組皆有有理畫法。一般辨識化約為四正則核心與恰有兩條三度線的核心。

## 重跑

存檔結果使用 macOS arm64、Python 3.15.2 與 Lean 4.19.0。在 Repo 根目錄執行下列命令。

~~~sh
dir=research/rank-four-segment-orders/laman-directions
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/results.json"
cmp "$dir/results.json" "$out/results.json"
lake env lean -DwarningAsError=true "$dir/LamanDirections.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

命令 `python3 -B "$dir/replay.py" --input candidate.json` 可讀入自訂候選。欄位 `blocks` 是從零開始編號的各支撐線鄰點分組。`abscissas` 用 `[u,v,"value"]` 為每個接點指定一次有理座標。`error` 是正有理容差字串。程式回傳有理線方程 `ax+by+c=0`，或回傳該組候選座標下造成阻礙的滿秩誘導子圖。

[重訪區塊環的交錯判準](interlacement-stress/README.zh-TW.md)完整刻畫單位循環相依，並給出較稠密載體的可實現條件。

[兩條三度線及遍及支撐的閉跡](spanning-trail/README.zh-TW.md)完整分類單一路徑與單一遍及閉跡，涵蓋各種邊割。

[區塊閉跡分離](two-closed-separation/README.zh-TW.md)證明四正則載體在每個非單點割至少六個接點、區塊出現圖至少三環時都有有理畫法，另給出二環的充分條件與跨兩接點割的三環反例。

[兩條重訪支撐線](single-private-pair/README.zh-TW.md)完整分類兩環各有一條私有支撐線的情形，構造適用於任意割大小。

[實質六割辨識](low-private-trail/README.zh-TW.md)完整分類每個實質割至少六個接點的簡單四正則載體，在多項式時間處理包含自由支撐線的分組配置。
