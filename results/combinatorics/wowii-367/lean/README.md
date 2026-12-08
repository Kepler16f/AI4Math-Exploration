# WOWII 第 367 题：Lean 4 形式化（部分）

这是中文论文的形式化补件。代码使用 Lean 4.19.0 自带的库，不依赖 Mathlib。包含实际编译的输出，不包含 Lean 二进制文件。

## 复现

安装 Lean 4.19.0；若使用 elan，压缩包里的 `lean-toolchain` 会选定该版本。在解压后的目录运行：

```sh
lean --version
lean -DwarningAsError=true WOWII367.lean
```

`verify.log` 是实际运行结果。其中 `#print axioms` 输出了依赖；没有 `sorryAx`，也没有自定义公理。有限计算使用内核可检查的 `decide`，没有使用 `native_decide`。

## 已核验

| Lean 定理 | 检查内容 |
| --- | --- |
| `tree_leaf_identity` | 由正度数列表和度数和 (2(n-1)) 推出叶数与分支超额的恒等式。 |
| `min_sum_of_branching_excesses` | 给出互异分支超额的最小和。 |
| `parity_bound_from_counts` | 由边分区和支配计数推出含奇偶项的界。 |
| `strict_mode_from_edge_data` | 从论文的边数、度数和全支配计数假设推出严格众数版的 (4,ddle 3t)。 |
| `weak_mode_failure_profiles`, `twelve_tight_counts`, `branching_degrees` | 并列版若失败，只能有 4 或 12 个顶点；核对十二顶点边界的计数与两个分支度数。 |
| `path4_witness`, `sharp8_witness`, `tied12_witness`, `concrete_minima_no_smaller` | 对三个显式边表核对度数、支配集和最小性，所得全支配数依次是 2、4、5。 |
| `labeled_core_counts` | 核对论文两种已给定核心上的编码计数：14 与 6。 |

## 仍未形式化的连接

本文件没有从 Mathlib 的 `SimpleGraph` 或等效的通用有限树定义出发，自动推出 `strict_mode_from_edge_data` 中所有图论计数假设。也没有在 Lean 中证明每棵十二顶点反例均对应于两种核心之一，以及核心编码与树同构类一一对应。上述两步由论文中的数学证明给出，因此不能将此文件称为整篇论文或“恰有 21 个非同构反例”的端到端 Lean 形式化。

题目来源：[UHD Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)；[原论文，猜想 6](https://math1um.github.io/Research/r05.pdf#page=12)。
