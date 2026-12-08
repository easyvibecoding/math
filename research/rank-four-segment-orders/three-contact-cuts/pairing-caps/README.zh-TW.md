# 秩四線段表示的多項式時間辨識

[English](README.md) · [論文](paper.pdf) · [獨立複審](REVIEW.md) · [辨識程式](recognize.py) · [Zenodo v2](https://doi.org/10.5281/zenodo.24961301) · [Zenodo v1 封存](https://doi.org/10.5281/zenodo.24945448)

定理 1 回答 Dobler 等人第 7 節的辨識問題。每條超邊最多四點，每點最多屬於兩條超邊。以互異平面點及互異閉線段實現指定隸屬，允許線段相交與重疊。判定可在多項式時間內完成，可行實例有有理座標實現。 [原始問題第 7 節](https://arxiv.org/html/2411.13985v4#S7)

算法先化約成接點載體，移除低度數支撐線，並分解一、二接點割。剩下的致密載體若有三、四接點割，可以直接接合。四接點割最小的四線與五線情形使用有理端口證書，較大情形用補邊或補三角形。割較大時套用四正則分類與刪除單接點定理。

## 使用辨識程式

輸入以 `vertex_count` 指定點數，`edges` 列出每條超邊包含的點，編號從零開始。例如 `{"vertex_count": 3, "edges": [[0, 1], [1, 2]]}` 可實現。

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
python3 -B "$dir/recognize.py" input.json
~~~

輸出包含可行與否及判定分支。程式目前只回傳判定。也可用 `--carrier` 直接輸入支撐線陣列，自由支撐線用一個接點區塊，指定分組用兩個區塊，每個接點在兩端各列一次。

## 重跑驗證

~~~sh
dir=research/rank-four-segment-orders/three-contact-cuts/pairing-caps
out=$(mktemp -d)
python3 -B "$dir/replay.py" > "$out/deletion.json"
cmp "$dir/results.json" "$out/deletion.json"
python3 -B "$dir/small_boundary.py" > "$out/small.json"
cmp "$dir/small-results.json" "$out/small.json"
python3 -B "$dir/repeated_controls.py" > "$out/repeated.json"
cmp "$dir/repeated-results.json" "$out/repeated.json"
python3 -B "$dir/small_port_types.py" > "$out/ports.json"
cmp "$dir/port-results.json" "$out/ports.json"
python3 -B "$dir/recognition_replay.py" > "$out/decision.json"
cmp "$dir/recognition-results.json" "$out/decision.json"
python3 -B "$dir/pdf-review/check_ports.py" "$dir/port-certificates.json" --negative-controls > "$out/checked-ports.json"
cmp "$dir/pdf-review/port-results.json" "$out/checked-ports.json"
python3 -B "$dir/pdf-review/check_ray_coverage.py" "$dir/port-certificates.json" > "$out/checked-rays.json"
cmp "$dir/pdf-review/ray-results.json" "$out/checked-rays.json"
lake env lean -DwarningAsError=true "$dir/PairingCaps.lean"
bash scripts/build-papers.sh "$out" "$dir/paper.tex"
~~~

精確檢查包含 2,226 個有理端口見證，並逐筆核對 1,944 個小載體分組及其重新標號。Lean 4 核對割的奇偶性與線段上分母的正值。一般辨識定理由書面幾何論證和有限證書共同支持。多項式界適用於判定時間，完整座標構造的位元長度上界仍待確定。
