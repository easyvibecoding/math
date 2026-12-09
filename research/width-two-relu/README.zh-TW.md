# 寬度二 ReLU 驗證的輸入域分界

[English](README.md) · 繁體中文 · [整合論文](../narrow-relu-verification/README.zh-TW.md)

ReLU 網路每個隱藏層只有兩個神經元，能判定是否存在讓輸出為零的輸入嗎？對明列有理權重、單輸入、標量輸出的網路，如果輸入是整段有理端點閉區間，問題在多項式時間內可解。如果輸入限於四進位長度 $n$、每一位只能是 $1$ 或 $3$，問題是 NP-complete，$n$ 用二進位表示也成立。[論文](paper.pdf) · [LaTeX 原稿](paper.tex) · [Lean 4](WidthTwoReLU.lean)

連續版逐層保留真正可達的線段。深度 $L$ 的隱藏狀態集合可用至多 $1+\binom{1+2L}{2}$ 條線段表示。每層至多在原有直線的仿射像之外增加兩條座標軸。合併共線線段時保留空隙，因為空隙會影響零點是否存在。

離散版每讀一位使用四層，每層寬度二，將選中的權重和與未讀的數字一起保存在一個純量。權重為 $2$、目標為 $1$ 時，兩個合法四進位輸入都不會使輸出為零，整段區間中的 $7/24$ 則是同一個網路的零點。[原始問題與定義](https://arxiv.org/abs/2610.06092v1)

第二版把連續結果推廣到任意維度、以有理不等式明列的輸入域及輸出目標。第一次有座標被截成零時，每個相關分支會落在一條座標軸的區間上。先用精確線性規劃求端點，再接原本的線段演算法。這也給出寬度二迭代網路在一元編碼時限下的多項式時間演算法。輸入維度任意且以不等式表示時，判定問題在對數空間歸約下為 P 完全。[迭代模型，第六節](https://arxiv.org/html/2611.02840v1#S6)

實作與獨立證書請見[有理多面體的精確驗證器](polyhedral-verifier.zh-TW.md)。

## 重跑

在 repo 根目錄執行以下指令。Python 3.10 以上即可執行有理數檢查。

```bash
python3 -B research/width-two-relu/verify.py research/width-two-relu/gap.json
python3 -B research/width-two-relu/check.py
python3 -B research/width-two-relu/check_discrete.py
python3 -B research/width-two-relu/check_polytope.py
python3 -B research/width-two-relu/discrete.py 1 2
lake build WidthTwoReLU
lake env lean -DwarningAsError=true research/ProofAudit.lean
```

JSON 驗證器檢查整段 $[0,1]$。隱藏層或輸出層每一列是 `[第一座標權重, 第二座標權重, 偏置]`。可選的 `input_affine` 有兩列 `[斜率, 截距]`，預設 $x\mapsto(x,0)$。分數請用 `"1/4"` 這類有理數字串。

平面多胞體的延伸以 240 組精確算例與啟用型態窮舉對照。把耦合的三角形輸入用座標外框取代，會誤報零點。原有程式逐層比對 640 個網路、核對 1,555 個編碼後的 Subset Sum 指派，並將 1,600 個區間查詢和窮舉對照。二進位長度測試包含 $n=10^{100}$。線段空隙的反例跑出精確值域 $[1/4,3/4]$。本機重跑環境為 macOS 27.2.1、arm64、Python 3.15.2 與 Lean 4.19.0。

Lean 驗證支撐直線數、區間像的連通性、正規化線段的 $m\le k^2$ 二次上界、讀數字構件和累加不變量，以及第一次截斷的分解。更緊的線段數上界、線性規劃歸約、位元成本與二進位 $n$ 的 NP 證書在論文中證明。

## Zenodo

- [v2（2026 年 12 月 2 日）](https://doi.org/10.5281/zenodo.24747196)
- [v1（2026 年 12 月 2 日）](https://doi.org/10.5281/zenodo.24745254)

## 跨論文證明鏈

本機稿件與 Lean 原始碼對應[第二版 DOI](https://doi.org/10.5281/zenodo.24747196)，初版仍可查閱。[第一版 DOI](https://doi.org/10.5281/zenodo.24745254)

[主張索引](../claim-index.json)登錄 Lean 核對的直線幾何、首次截斷與累加引理，也標出由論文證明的複雜度分類和可重跑的精確算例。[稽核指令](../claim-index.md)
