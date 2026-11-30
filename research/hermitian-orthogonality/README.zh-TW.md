# 三維 Hermitian 正交與三能階量測

[English](README.md) · [論文 PDF](paper.pdf) · [Hermitian 定理的 Lean 4 證明](HermitianOrthogonality.lean) · [量測的 Lean 4 證書](QutritContexts.lean)

- **複數正交嵌入。** 無四環的連通二分圖上，三維 Hermitian 正交嵌入是 $\exists\mathbb C$-complete。此結果涵蓋只要求邊正交與忠實兩種版本。16 頂點的 Möbius–Kantor 圖可以用複數方向忠實嵌入，但沒有實數正交嵌入。 [精確算術見證](field-examples.json)
- **三能階量測。** primitive 整數座標絕對值至多四時，全部 110 個完整基底可以一致著色。放寬到五時，已知 Bub 構造的 49 個方向、36 個完整基底給出矛盾。在「補完半徑二整數立方格內每一對正交方向」得到的 86 個基底中，36 達到最小值。 [重現結果](context-verification.json) · [下界證書](minimum-contexts-certificate.json)
- **量子查詢。** 把 $N$ 個 Fano 構件排成已知標籤的鏈，嵌入存在就等價於沒有標記邊。在這個輸入承諾下，有限錯誤率的經典與量子鄰接查詢量分別為 $\Theta(N)$ 和 $\Theta(\sqrt N)$。

複數轉換延伸本 repo 前兩篇的實數嵌入與實現空間研究。 [實數正交嵌入](../orthogonal-embeddability/README.zh-TW.md) · [正交實現空間](../orthogonal-realization-spaces/README.zh-TW.md)

## 重現與驗證

Lean 核對忠實 Hermitian 轉換、二分圖上 Hermitian 與複雙線性嵌入的等價、排除多餘點線關聯的構件，以及 MacLane 與 Fano 構造的座標代數。Lean 也核對 36 基底見證的正交與著色矛盾、110 基底清單的著色，以及加權擊中集合下界。複雜度與查詢歸約的證明收錄在論文。Python 用精確算術核對完整基底枚舉與 197 節點的最少基底證書。

本機使用 macOS arm64、Python 3.15.2 與 Lean 4.19.0。搜尋下界證書時使用 Python 3.12.8 與 SciPy 1.16.1。以下驗證指令從 repo 根目錄執行，Python 部分使用 3.10 以上的標準函式庫，Ubuntu、macOS 與 WSL 2 均可重現。

~~~sh
lake build
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/hermitian-orthogonality/verify_contexts.py |
    diff -u research/hermitian-orthogonality/context-verification.json -
python3 -B research/hermitian-orthogonality/verify_field_examples.py |
    diff -u research/hermitian-orthogonality/field-examples.json -
bash scripts/build-papers.sh /tmp/math-papers
~~~

搜尋指令會在指定整數立方格中列舉完整基底、檢查可滿足性，並從矛盾的基底集合移除冗餘設定。見證指令會匯出已認證的 36 個完整基底座標。

~~~sh
python3 -B research/hermitian-orthogonality/verify_contexts.py --search 5
python3 -B research/hermitian-orthogonality/verify_contexts.py --witness
~~~

## Zenodo DOI

- Hermitian Orthogonality in Dimension Three and Certified Qutrit Measurement Menus · [10.5281/zenodo.24682352](https://doi.org/10.5281/zenodo.24682352)
