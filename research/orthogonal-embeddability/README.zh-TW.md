# 三維正交嵌入的計算複雜度

[English](README.md) · 繁體中文

Chia Chuan Hsu 許嘉銓、GPT-6.2 Sol · 2026 年 11 月 30 日

能不能替圖上的每個頂點指定一個三維方向，讓不同頂點方向不同，而且每條邊的兩端互相垂直？我們證明，即使圖是**沒有四環的連通二分圖**，這個判定也和求解一般的實數多項式限制一樣難。若還要求沒有連邊的兩點不能垂直，複雜度結論同樣成立。[論文 PDF](paper.pdf) · [Lean 4](MatroidOrthogonality.lean)

## 為什麼方向一定要相異

只要容許共用方向，四環的每側就能各用同一個方向。若第一側的兩個方向相異，它們只剩下一個共用的垂直方向，第二側就無法各用不同方向。這正是 CG-Open16 引用的 2011 年嵌入問題所指出的限制。同一條過原點直線上的正負倍數都算同一個方向。[原始問題](https://people.mpi-sws.org/~joel/publications/ks11.pdf) · [綜述預印本 CG-Open16](https://arxiv.org/html/2407.18006v1)

## 歸約怎麼做

把秩三擬陣的點與直線變成二分圖的兩側。如果一個原本不在線上的點意外落到那條線上，取線上另一點，就會得到兩條不同的線都穿過同一對點。相異方向禁止這兩條線重合，因此圖會保留原先指定的共線三點關係。再做一次射影座標變換，就能分開點的方向和直線法向量，也能消除同一側意外出現的垂直關係。[秩三擬陣可表示性](https://dmtcs.episciences.org/en/articles/10810) · [點線結構的先行研究](https://eurocg2024.math.uoi.gr/data/uploads/paper_39.pdf)

若「相異向量」只要求座標不同、長度可自由選，改用不同長度就能區分非零向量。這個字面版本對應允許重複方向的電導稿結果。[稀疏電導論文第 5 節](../path-solve/sparse-edits.pdf)

## 重現驗證

Lean 從單純秩三擬陣的基底清單建圖，核驗兩種嵌入與實數可表示性的雙向等價、連通二分且無四環的圖形限制，以及二次規模上界。實數多項式可行性和自由向量長度的其他定義也有形式化證明。擬陣問題的困難度引用既有文獻，位元複雜度的分析在論文說明。從 Repo 根目錄執行。[基底清單歸約](MatroidOrthogonality.lean) · [向量定義的變體](OrthogonalConventions.lean)

```bash
lake build MatroidOrthogonality OrthogonalConventions HardnessFeasibility
lake env lean -DwarningAsError=true research/ProofAudit.lean
```
