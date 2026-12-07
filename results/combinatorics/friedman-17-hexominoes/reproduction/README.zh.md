# Friedman #17：35 种六连方的最小辨识框已全部确定

[2008 年原题](https://erich-friedman.github.io/mathmagic/0708.html)和[开放题清单 #17](https://erich-friedman.github.io/mathmagic/unsolved.html)所问的六连方最小面积，按自由形状计，共有 35 个答案：

| 最小面积（格） | 15 | 16 | 17 | 18 | 19 | 20 | 22 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 形状数 | 5 | 16 | 8 | 1 | 3 | 1 | 1 |

- [完整 35 种形状表及最小框图](table.md)。
- [本轮最后五种的图表](followup/five.md)：19、19、19、20、22 格。
- [穷举完备性说明](followup/PROOF.zh.md)和[复现命令](followup/REPLAY.md)。
- `minima.jsonl` 给出所有目标、最小框格坐标和不重叠的目标放置。运行 `python3 verify.py minima.jsonl` 可独立复核 35 个上界见证；最小性所需的完整负结果在 `baseline/` 和 `followup/`。
- `baseline/` 是前一轮的历史快照，保留其已验证的 30 种答案和最初给其余五种的区间。那五个区间由本轮表格取代。

**边界。** 框允许有孔，拼块比较不限面积。这不是只用相同六连方铺满框的计数，也不是对七连方最小值或任意大小多连方的一般解。此前关于所有六连方都有辨识框的构造仍有效。
