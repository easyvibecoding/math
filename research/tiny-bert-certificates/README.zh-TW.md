# 在真正訓練過的 Tiny BERT 上核驗局部穩定性

[English](README.md) · 繁體中文

固定 Tiny BERT 的公開版號、兩句話和分詞結果，讓同一個連續參數 \(t\) 在兩個詞元的四個嵌入坐標上等量反向擾動。驗證一路穿過兩個 Transformer 區塊、LayerNorm、GeLU、pooler 和最終分類頭。分數差全程以正值為通過條件。 [模型固定提交](https://huggingface.co/Facececersek/bedrock-sentiment-tiny/commit/16175109a6e476cee0c388d2aac37429ecf964dd)

| 句子 | 可核驗的擾動半徑 | 原分類分數差下界 |
| --- | ---: | ---: |
| Excellent movie. | \(2^{-20}\)，單區間 | \(>3.152\) |
| Excellent movie. | \(2^{-17}\)，八個相接區間 | \(>3.152\) |
| I hated it. | \(2^{-24}\)，單區間 | \(>2.573\) |

從 \(2^{-28}\) 的相同擾動域出發，逐座標區間法和逐注意力列的分數盒頂點最佳化都得到跨零的分數差包圍。保留共同參數的 Taylor 證書，對第一句得到嚴格正下界 3.901。第一句用單區間驗到 \(2^{-19}\) 已經無法判定，再切成八段可擴張半徑。這些未判定只說明包圍界太寬。 [84 列證書](certificate.json) · [八區間證書](split-certificate.json)

每項權重用檔案中的精確 dyadic 值，`exp`、平方根和 GeLU 的常態積分都用向外的界。檢查程式從固定權重重算每列，成功拒絕把正下界篡改一格的證書。另外也比較了 PyTorch 浮點推論的分詞和原句 logit。可證結論涵蓋這兩個固定輸入的指定嵌入方向與精確實數模型。 [查核結果](controls.json)

將同一個數加到某個詞元的所有嵌入坐標，會在 LayerNorm 第一步扣平均時抵銷。Lean 4 驗了任意實數的這個抵銷式和最後判定分數差為正的推論。實際權重上的區間數值由 Python 重播。共同位移的對照共 14 組，保留共同方向時的結果逐位元一致。 [Lean 4](SharedPerturbation.lean) · [重跑指令與數學範圍](README.md)

在同一個正例做三輪輪換測試，逐座標區間、分數盒頂點和共享 Taylor 的中位尋界時間分別約 1.72、1.76、2.49 秒。八區間證書共 2,311 bytes，重播約 19.7 秒。這是同機的局部成本。 [原始時間與記憶體](timings.json)

已有研究建立仿射區間、Transformer 魯棒驗證與分數盒內的最優 softmax 界。本次有核驗的進展是將同一個擾動一路保留到真實已訓練模型的分類輸出，並用清楚的正例和未判定例量出其適用範圍。完整 Vertex-CROWN、其他模型、獨立多維擾動和浮點實作誤差仍待對照。 [既有 Transformer 證書](https://arxiv.org/abs/2002.06622) · [Vertex-Softmax](https://arxiv.org/abs/2605.10974) · [Conic certification](https://arxiv.org/abs/2611.00585)
