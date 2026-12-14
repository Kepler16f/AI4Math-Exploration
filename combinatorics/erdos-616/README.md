# Erdős #616：局部相交与全局击中集

[Erdős #616 原题](https://www.erdosproblems.com/616)问：在一个 $r$ 一致集合族中，如果并集至多为 $3r-3$ 点的每个非空子族都有公共点，那么整个集合族最少需要多少点才能保证击中每条边？

**本项目已确定一般 31 阶和 36 阶的精确值，不限制总点数。任意阶的原题仍未解决。**

| 阶数与结论 | 论文 | 本项目的证明与核验 |
| --- | --- | --- |
| 31 阶：$t(31)=6$ | [PDF](../erdos-616-rank-31/paper/manuscript.pdf) · [LaTeX](../erdos-616-rank-31/paper/manuscript.tex) | 从 Stone 归约留下的混合构型出发，用重复点计数得到矛盾。Lean 核验解析收尾、下界和局部预算的反例；三项外部归约单独复跑。[源码与复现](../erdos-616-rank-31/README.md) |
| 36 阶：$t(36)=7$ | [PDF](../erdos-616-rank-36/paper/manuscript.pdf) · [LaTeX](../erdos-616-rank-36/paper/manuscript.tex) | 用星形重定位、临界族归约和有限避让证书排除构型。Lean 核验下界及解析推导；五项有限排除由独立 C++ 检验器复核。[源码与复现](../erdos-616-rank-36/README.md) |

两篇论文分开撰写，分别说明对已有结果的依赖和实际核验范围。两篇都没有把外部计算描述为端到端 Lean 证明。
