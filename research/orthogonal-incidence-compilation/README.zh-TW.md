# 正交實現如何共用非關聯構件

[English](README.md)

如果原圖已有三條邊把某個點連到某條線，這組點線在任何相異射線的三維正交嵌入中都不可能相接。對剩下的配對，可以讓同一個點共用一條輔助線，也可以讓同一條線共用一個輔助點。

把剩下的 $r$ 組配對看成二分圖，取大小為 $\tau$ 的最小頂點覆蓋。新圖只增加 **$r+\tau$ 個頂點與 $2r+\tau$ 條邊**，在這種構件配置下達到最小值。先前的 21 頂點二次體例子不需要新增頂點。若原圖有 20 組獨立關聯，逐對加路徑會新增 760 個頂點，共用後降為 400 個。

論文也證明，把這些構件從實現概形中忘掉會得到光滑滿射。每個幾何纖維都是數條射影直線乘積的非空開子集。

## 研究材料

- [PDF 論文](paper.pdf)及 [LaTeX 原稿](paper.tex)
- [Lean 4 建圖與反向證明](IncidenceCompilation.lean)及 [Lean 4 幾何延伸](SharedIncidenceGeometry.lean)
- [關聯編譯器](compile_incidence.py)、[證書驗證](verify_compilation.py)及[實測紀錄](verification.json)
- [三維正交實現空間](../orthogonal-realization-spaces/README.zh-TW.md)及[複數 Hermitian 正交](../hermitian-orthogonality/README.zh-TW.md)

Lean 驗證三邊路徑強制非關聯、正交嵌入還原原始關聯、頂點計數和匹配下界。也驗證無限體上的幾何延伸，以及已給定延伸順序時的嵌入等價。手稿證明任意方案都有這種順序，並證明實現概形、圖的性質與最小覆蓋的存在性。程式核對同大小的匹配與頂點覆蓋、全部 512 張有標籤的 $3\times3$ 關聯表，以及一個同時使用兩種共用方式的整數座標證書。

## 重現

在儲存庫根目錄執行。使用專案指定的 Lean 版本、Python 3.10 以上和 XeLaTeX。Linux CI 使用 Ubuntu 24.04，本機的證書檢查在 macOS arm64 重跑。

```sh
lake build IncidenceCompilation SharedIncidenceGeometry
lake env lean -DwarningAsError=true research/ProofAudit.lean
python3 -B research/orthogonal-incidence-compilation/verify_compilation.py \
  | diff -u research/orthogonal-incidence-compilation/verification.json -
bash scripts/build-papers.sh /tmp/math-papers
```

輸入格式範例為 `{"points":["A","B"],"lines":{"x":["A"],"y":["B"]}}`。每條線列出所有屬於它的原始點。輸出包含剩餘配對、匹配、頂點覆蓋與編譯後的二分圖。

```sh
python3 -B research/orthogonal-incidence-compilation/compile_incidence.py incidences.json
```

## Zenodo DOI

- Sharing Nonincidence Guards in Orthogonal Realizations · [10.5281/zenodo.24682146](https://doi.org/10.5281/zenodo.24682146)
