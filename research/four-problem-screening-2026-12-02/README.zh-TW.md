# 2026 年 12 月 2 日四題研究紀錄

[English](README.md) · 繁體中文 · [Zenodo v2](https://doi.org/10.5281/zenodo.24854141)

- **寬度二 ReLU。** 有理閉區間上的零點判定在 P。有限四進位 $\{1,3\}$ 輸入域則是 NP-complete，長度採二進位編碼也成立。第二版另涵蓋由有理線性不等式明列的輸入域和目標集合，以及一元編碼時限的迭代。[Zenodo v2](https://doi.org/10.5281/zenodo.24747196) · [Zenodo v1](https://doi.org/10.5281/zenodo.24745254)
- **三維複數投影。** 強滿足性為 $\exists\mathbb R$ 完全。117 變數的顯式模板強制秩一，再以 $yz=-1$ 與 $\overline y z=-1$ 強制射影標量為實數。[Zenodo](https://doi.org/10.5281/zenodo.24746047)
- **零邊秩三 PSD 補全。** 最大度數至多三時，只有 $K_4$ 分量會造成無解。連通、最大團大小為三的四正則圖上，問題是 $\exists\mathbb R$ 完全。七環補圖是最小負例之一。[Zenodo](https://doi.org/10.5281/zenodo.24746617) · [論文與 Lean](https://github.com/easyvibecoding/math/tree/7ea966642d990731ca0bcf60fe374308d228fc4e/research/degree-four-psd)
- **整權重 $2\operatorname{MAX}_7$。** 任意有限組有理點皆可精確插值，已知局部公式時也可拼接有限個射線鄰域。64 個點值與 180 個局部值及方向導數通過精確測試。另成功重跑 Rueß 等人的有理權重恆等式，合併該表示式的重複項可把共同分母從 30,240 降到 5,040。Cheng 的 6 倍證書與有限字典阻礙目前缺公開附檔可重跑，2 倍的全域問題仍待解。[Cheng §5–8](https://arxiv.org/html/2611.27018v1#S5) · [Rueß 等人的證書](https://github.com/kilianar/max-relu-certificates/blob/8eccc53a9ce1111b8abd8b5443864373d9aa1301/certificates/certificate_7_3.json)

有限取樣的分界另有一份[工作稿](finite-interpolation.pdf)。固定第一層只取每個座標的正部與負部，即可用每條射線四個第二層神經元，吻合有限處指定的整係數線性函數。這組第一層能通過任意有限次最大值測試，且即使第二層容許實數權重，也無法全域表示三個數的最大值。Lean 核對四個神經元的恆等式、有限組合與整數層的縮放性質。幾何構造與寬度下界在稿件中證明。

```sh
python3 -B research/four-problem-screening-2026-12-02/max7_samples.py
```
