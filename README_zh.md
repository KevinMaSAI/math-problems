# Math Problems

[English](README.md) · **中文**

这里收录了 [Qiyuan Ma](https://orcid.org/0009-0000-9532-0821) 整理的 **9 个研究主题、13 篇数学预印本**，以及相应的 LaTeX 源码、证明材料和计算记录。

[研究概览（英文 PDF）](overview.pdf) · [逐篇目录与验证材料](CONTENTS.md) · [版本与来源](history.md) · [Lean 4](lean/)

## 按主题阅读

| 主题与材料 | 研究问题与范围 | 论文 |
| --- | --- | --- |
| [倍边图](preprints/doubled-graphs/) | 最大度不超过 3 的图与一族度数无上界的图的局部不规则边染色。 | [PDF](preprints/doubled-graphs/paper.pdf) · [Lean 4（D4）](lean/DOUBLED_GRAPHS.md) |
| [停车函数](preprints/parking-functions/) | 哪些相邻比较模式对应的停车函数最多？ | [PDF](preprints/parking-functions/paper.pdf) · [Lean 4](lean/MathProblems/ParkingFunctions/Main.lean) |
| [对称酉矩阵正交基](preprints/symmetric-unitaries/) | 给出 3 至 67 各奇数维的构造。一般奇数维情形仍未解决。 | [PDF](preprints/symmetric-unitaries/paper/paper.pdf) · [Lean 4（一般约化、三阶与五阶）](lean/SYMMETRIC_UNITARY_REDUCTION.md) |
| [李子代数](preprints/lie-subalgebra/) | 针对陶哲轩提出的问题，给出一组候选完备关系。 | [PDF](preprints/lie-subalgebra/paper/paper.pdf) |
| [集合划分](preprints/threshold-four/) | 按大小至少为 4 的块数计数，研究所得多项式的负单根。 | [PDF](preprints/threshold-four/threshold4_paper.pdf) |
| [平衡二元矩阵](preprints/balanced-arrays/) | 固定 4 列、每行至多两个 1，按共同列和计数，研究多项式的实根。 | [PDF](preprints/balanced-arrays/balanced_arrays_u24_paper.pdf) |
| [长循环排列](preprints/long-cycles/) | 限制最小循环长度，给出超越数多项式实根性与交错性的候选证明。 | [PDF](preprints/long-cycles/Long-Cycle-Excedance-Preprint.pdf) |
| [整数进制展开](preprints/integer-base-expansions/) | 研究平方词、回文、有理平移与因子熵。 | [1](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [2](preprints/integer-base-expansions/paper2-powers-palindromes-growing-multipliers.pdf) · [3](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [4](preprints/integer-base-expansions/paper4-factor-entropy-threshold.pdf) · [5](preprints/integer-base-expansions/paper5-affine-separation-transcendental-family.pdf) · [平方词](lean/TERNARY_OPTIMALITY.md) · [上界 4](lean/MathProblems/CantorPalindrome/Main.lean) · [上界 145](lean/MathProblems/CantorUniformTranslation/Main.lean) |
| [五个阶乘](preprints/five-factorials/) | 使五个阶乘变成平方数的整数平移的有限性。 | [PDF](preprints/five-factorials/five-factorials.pdf) |

## Lean 4 形式化证明

[本地复现](lean/README.md) · [521 项公理审计](lean/Audit.lean) · [独立检查定理表述](lean/Specification.lean) · [GitHub Actions](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml)

### 倍边图的局部不规则二染色

在顶点依次为 $0,\ldots,2k$ 的奇圈上加一条连接 0 和 2 的弦，再取补图，得到 $G_k$。**对每个整数 $k\ge 2$，把 $G_k$ 的每条边复制成两条平行边后，都能用红、蓝两色合法染边。** 具体来说，每条红边两端的红度不同，每条蓝边两端的蓝度不同。两条平行边可以异色。

[原稿](preprints/doubled-graphs/paper.pdf)证明了奇数 $k\ge 3$ 的情形。Lean 证明补上了 $k=2$ 的五顶点构造，与 $k=3$ 的七顶点构造一起覆盖奇偶两种起点。D4 扩张把补图中的一条边换成五边路径，使 $k$ 增加 2，并保证下一次扩张所需的两个端点蓝度仍然不同。

Lean 还证明了该图族的边数、度数和连通性，给出了五圈上等量增加色度会失败的例子，并证明了奇数 $k$ 时带红度奇偶限制的划分不可能存在。此次形式化未覆盖论文中最大度不超过 3 的完整定理，也未解决一般猜想。

[D4 扩张](lean/MathProblems/DoubledGraphs/LiftTheorem.lean) · [全部整数 $k\ge2$](lean/MathProblems/DoubledGraphs/FamilyInduction.lean) · [划分定理](lean/MathProblems/DoubledGraphs/Partition.lean) · [证明与复现](lean/DOUBLED_GRAPHS.md)

### 三元词中的长平方词与最优常数

设三元词 $W$ 的长度为 $L$，至多含六种不同的回文子串（含空词）。对任一长度为 $m$ 的连续子串及其任一正周期 $p$，要求 $4m<9p$。

**当 $L\ge 10$ 时，必含平方词 $UU$，即非空词 $U$ 的两次相邻重复，且 $L\le 20|U|$。** 这里要求根长 $|U|$ 取自指定数列 $\ell_s=(4\cdot 2^s-(-1)^s)/3$，即 $1,3,5,11,21,43,\ldots$。这一结果强化了[原论文定理 3.2](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf)给出的 $L\ge 64$、$L<128|U|$。

- **起始长度。** 固定严格界 $L<21|U|$，最小起始长度是 **10**。长度 9 的合格词 `010120101` 只有根长 2 的平方词，2 不在数列中。
- **系数。** 固定起始长度 10，非严格界的最小系数是 **20**。合格词 `00120012201200122001` 的平方词根长只有 1、4、8，其中仅 1 符合要求，恰好取等。因此严格界 $L<C|U|$ 成立当且仅当 $C>20$，最小整数系数是 **21**。

取消指定根长的限制后，对 $L<21|U|$ 而言，最小起始长度降到 [8](lean/MathProblems/TernarySixPalindromes/OptimalArbitrary.lean)。

[最优性定理](lean/MathProblems/TernarySixPalindromes/Optimality.lean) · [非严格界](lean/MathProblems/TernarySixPalindromes/OptimalNonstrict.lean) · [反例](lean/MathProblems/TernarySixPalindromes/OptimalCounterexamples.lean) · [证明与复现](lean/TERNARY_OPTIMALITY.md) · [原定理与无限词推论](lean/TERNARY_SIX_PALINDROMES.md)

### 哪些相邻比较编码对应的停车函数最多？

用 A、D、T 分别表示相邻两项的严格上升、严格下降和相等。下表列出了所有能达到最大值的编码。Lean 已对任意正整数长度证明这一分类。

| 停车函数长度 | 全部最大编码 |
| --- | --- |
| 1 | 空编码 |
| 2 | A、D、T，每类恰有一个停车函数 |
| 奇数 $n \ge 3$ | 只有从 A 开始的交替编码。例如 $n=5$ 时只有 ADAD。 |
| 偶数 $n \ge 4$ | 两个方向的交替编码并列。例如 $n=4$ 时为 ADA 和 DAD。 |

因此，计算最大值时，只需统计从 A 开始的交替编码所对应的停车函数个数。论文给出的子集递推算法尚未形式化。

[论文](preprints/parking-functions/paper.pdf) · [中文证明](preprints/parking-functions/docs/proof_zh.md) · [Lean 主定理](lean/MathProblems/ParkingFunctions/Main.lean) · [证明说明](lean/PARKING_FUNCTIONS.md)

### 康托集平移与三进制回文

[同一篇论文](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf)中的两个问题都考察 $x+\tau$ 的小数部分在规范三进制展开中的连续回文。区别在于如何选取平移量 $\tau$ 和康托点 $x$。

**固定一个平移量，对所有点都有效。** 论文给出了一个三进制循环节为 142 位的有理数 $\tau$，并对所有无理康托点证明了上界 **145**。Lean 将结论扩展到整个三分康托集，包括有理点和端点。

有一个有理康托点和一个无理康托点，它们平移后的三进制小数从第 94 位到第 238 位都构成长度为 145 的回文。因此，即使只考虑无理点，145 也是这个固定平移量的最优上界。证明没有比较不同平移量的优劣。

Lean 还验证了一条[条件推论](lean/MathProblems/CantorUniformTranslation/Arithmetic.lean)。如果每个实代数无理数的规范三进制展开都含有任意长的回文，那么康托集中就没有代数无理数。这个前提仍未得到证明。

[统一上界](lean/MathProblems/CantorUniformTranslation/Main.lean) · [取到 145 的见证](lean/MathProblems/CantorUniformTranslation/Witness.lean) · [固定平移的最优性](lean/MathProblems/CantorUniformTranslation/Sharpness.lean) · [证明说明](lean/CANTOR_UNIFORM_TRANSLATION.md)

**给定任意平移量，再选一个点。** 对每个实数 $\tau$，都能选到一个康托点 $x$，使回文长度不超过 **4**。若 $\tau$ 是有理数，$x$ 也可取有理数。取 $\tau=3^{-13}$ 时，无论怎样选点，前 13 位小数中都含有长度为 4 或 5 的回文，因此 4 最优。

[上界 4](lean/MathProblems/CantorPalindrome/Main.lean) · [最优性证明](lean/MathProblems/CantorPalindrome/Sharpness.lean) · [证明说明](lean/CANTOR_PALINDROME.md)

### 奇数维对称酉矩阵正交基

Lean 证明了[论文第 2 节](preprints/symmetric-unitaries/paper/paper.pdf)的约化定理，适用于**任意正奇数维**，包括奇合数维。在论文的构造中，给定模长为 1 的偶对称频谱，所得矩阵构成复对称矩阵空间的正交基，当且仅当对所有 $i<j$ 都有 $E_{ij}=0$。相位归一化后，共有 $(n^2-1)/4$ 个实方程。

- **三阶。** [精确根式参数](lean/MathProblems/SymmetricUnitaryReduction/ExplicitThree.lean)满足唯一的复方程。由[一般定理](lean/MathProblems/SymmetricUnitaryReduction/Basis.lean)得到[六个对称酉矩阵组成的正交基](lean/MathProblems/SymmetricUnitaryReduction/ThreeBasis.lean)，迹内积的 Gram 矩阵为 $3I_6$。
- **五阶。** 重新编号后，一般构造与[已有的 15 个五阶矩阵](lean/MathProblems/SymmetricUnitaryFive/Main.lean)[逐项相等](lean/MathProblems/SymmetricUnitaryReduction/BridgeFive.lean)。由原先验证的 225 个迹内积可反推出标量方程成立。

一般奇数维的方程是否都有解仍未解决。论文中覆盖至 67 维的区间计算证书尚未形式化。

[证明与强化结果](lean/SYMMETRIC_UNITARY_REDUCTION.md) · [正交性充要条件](lean/MathProblems/SymmetricUnitaryReduction/Orthogonality.lean) · [五阶验证报告](lean/FORMALIZATION_REPORT.md)

## 阅读与复现

每个主题的目录保留了原仓库的文件结构。运行命令前，请先进入对应的项目目录。若说明针对压缩包，请先解压并进入指定目录。可从[停车函数的中文证明](preprints/parking-functions/docs/proof_zh.md)或[倍边图的中文说明](preprints/doubled-graphs/README_zh.md)开始。

各稿件的审阅状态与 AI 参与程度不同。计算证书只覆盖文中指定的步骤。引用时请使用相应论文的版本与署名，复用时请查阅各项目的许可说明。
