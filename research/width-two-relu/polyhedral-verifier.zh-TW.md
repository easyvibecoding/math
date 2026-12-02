# 寬度二 ReLU 的有理多面體精確驗證

[English](polyhedral-verifier.md) · 繁體中文

給定一組限制輸入的線性不等式，找出是否有某個輸入能通過 ReLU 網路、同時滿足所有輸出條件。有解時，原型會給可重播的有理輸入。無解時，另一支程式可單獨驗證證書。需 Python 3.10 以上。[論文 v2](https://doi.org/10.5281/zenodo.24747196)

在 repo 根目錄執行。

```sh
topic=research/width-two-relu
proof_dir=$(mktemp -d)
for case in witness triangle; do
  python3 -B "$topic/verify_polyhedral.py" --stats "$topic/polyhedral_examples/$case.json" > "$proof_dir/$case.json"
  python3 -B "$topic/check_certificate.py" "$topic/polyhedral_examples/$case.json" "$proof_dir/$case.json"
done
cat "$proof_dir/witness.json"
python3 -B "$topic/check_polyhedral.py"
python3 -B "$topic/benchmark_polyhedral.py"
```

第一例輸出精確見證 $(1/3,0,0)$。第二例的輸入是三角形 $x,y\ge0,\ x+y\le1$，目標要求 $x+y\ge3/2$，檢查器會確認無解。若把三角形換成座標外框，就會誤判有解。

JSON 的 `input`、`target` 每列都是「係數、右側上界」，兩條相反不等式可表示等號。`hidden` 是依序列出的隱藏層，每層容許一或兩個神經元，每列最後一項為偏置。目標作用在最後一層，若沒有隱藏層就直接作用於輸入。權重與界值可以輸入整數或 `"-7/9"` 形式的有理字串。支援無界、空集合及低維退化輸入域。

無解證書需要涵蓋全部 $3L+1$ 個分支。每層列出第一次有神經元截成零的三種情形，最後另查全程啟用。相鄰分支可在等號邊界重疊。檢查器重建完整分支清單，驗證 Farkas 矛盾、零狀態或有理對偶界，再用自己的線段傳播核對輸出。漏掉分支、對調順序、填入錯誤乘數或宣稱過窄的界限都會被拒絕。無界輸入會先加上由行列式界推得的有限搜尋盒，仍保留可達目標的見證。公式與完整理由請見[英文技術說明](polyhedral-verifier.md)。

低負載實測中，八層摺疊案例最多只保留 **2 條線段**，產生證書約 **4.92 ms**，獨立核對 **4.33 ms**，剪枝後的精確啟用型態窮舉則是 **143.95 ms**。同一例的證書為 **3,130 bytes**，產生器的 Python 配置峰值約 34.7 KB，窮舉約 13.2 KB。全程啟用就有解的反例中，先查該型態的窮舉約 **0.39 ms**，原型產生見證約 **5.87 ms**。四次重跑的原始時間、記憶體與 CPU 閒置率均已保留。[量測資料](polyhedral_benchmark.json)

16 個指定案例、64 個固定種子案例均通過，其中 40 個也以獨立頂點法核對，並拒絕 11 份錯誤證書。原型目前使用稠密有理數單純形法，大型輸入的分數可能很長，最壞時間也仍可能是指數級。數學上的多項式時間界使用多項式時間 LP 求解器。

在 macOS 量測時可加 `--mac-cpu-idle`，記錄執行前後各兩秒及量測期間的主機 CPU 閒置率。
