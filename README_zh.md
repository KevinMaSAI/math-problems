# Math Problems

[English](README.md) · **中文**

这里收录了 [Qiyuan Ma](https://orcid.org/0009-0000-9532-0821) 整理的 **8 个研究主题、12 篇数学预印本**，以及相应的 LaTeX 源码、证明材料和计算记录。

[研究概览（英文 PDF）](overview.pdf) · [逐篇目录与验证材料](CONTENTS.md) · [版本与来源](history.md) · [Lean 4](lean/)

## 按主题阅读

| 主题与材料 | 研究问题与范围 | 论文 |
| --- | --- | --- |
| [倍边图](preprints/doubled-graphs/) | 最大度不超过 3 时的局部不规则边染色。一般情形仍未解决。 | [PDF](preprints/doubled-graphs/paper.pdf) |
| [停车函数](preprints/parking-functions/) | 哪些相邻比较模式对应的停车函数最多？ | [PDF](preprints/parking-functions/paper.pdf) · [Lean 4](lean/MathProblems/ParkingFunctions/Main.lean) |
| [对称酉矩阵正交基](preprints/symmetric-unitaries/) | 给出 3 至 67 各奇数维的构造。一般奇数维情形仍未解决。 | [PDF](preprints/symmetric-unitaries/paper/paper.pdf) · [Lean 4 (n=5)](lean/MathProblems/SymmetricUnitaryFive/Main.lean) |
| [李子代数](preprints/lie-subalgebra/) | 针对陶哲轩提出的问题，给出一组候选完备关系。 | [PDF](preprints/lie-subalgebra/paper/paper.pdf) |
| [集合划分](preprints/threshold-four/) | 按大小至少为 4 的块数计数，研究所得多项式的负单根。 | [PDF](preprints/threshold-four/threshold4_paper.pdf) |
| [平衡二元矩阵](preprints/balanced-arrays/) | 固定 4 列、每行至多两个 1，按共同列和计数，研究多项式的实根。 | [PDF](preprints/balanced-arrays/balanced_arrays_u24_paper.pdf) |
| [长循环排列](preprints/long-cycles/) | 限制最小循环长度，给出超越数多项式实根性与交错性的候选证明。 | [PDF](preprints/long-cycles/Long-Cycle-Excedance-Preprint.pdf) |
| [整数进制展开](preprints/integer-base-expansions/) | 研究平方词、回文、有理平移与因子熵。 | [1](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [2](preprints/integer-base-expansions/paper2-powers-palindromes-growing-multipliers.pdf) · [3](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [4](preprints/integer-base-expansions/paper4-factor-entropy-threshold.pdf) · [5](preprints/integer-base-expansions/paper5-affine-separation-transcendental-family.pdf) · [Lean 4 (第 3 篇)](lean/MathProblems/CantorPalindrome/Main.lean) |

## Lean 4 形式化证明

[本地复现](lean/README.md) · [103 项公理审计](lean/Audit.lean) · [独立检查定理表述](lean/Specification.lean) · [GitHub Actions](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml)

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

### 康托集平移的最优回文上界

给定任意实数 $\tau$，都能在三分康托集中选取一个点 $x$，使 $x+\tau$ 的小数部分在规范三进制展开中只含长度不超过 **4** 的回文子串。若 $\tau$ 是有理数，$x$ 也可取有理数。

为什么不能降到 3？取 $\tau=3^{-13}$，无论怎样选取康托集中的点，前 13 位小数中都必有长度为 4 或 5 的回文子串。

论文还给出了一个固定的有理平移量，使康托集中的所有**无理点**平移后都满足回文长度上界 145。这一结论尚未形式化。

[论文](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [主定理](lean/MathProblems/CantorPalindrome/Main.lean) · [最优性证明](lean/MathProblems/CantorPalindrome/Sharpness.lean) · [证明说明](lean/CANTOR_PALINDROME.md)

### 五阶对称酉矩阵正交基

[论文第 3 节](preprints/symmetric-unitaries/paper/paper.pdf)给出的 15 个五阶对称酉矩阵构成复对称矩阵空间的一组正交基。Lean 验证了对称性、双侧酉性、全部 225 个迹内积、复线性无关和张成性。形式化仅覆盖 $n=5$ 的显式构造。

[主定理](lean/MathProblems/SymmetricUnitaryFive/Main.lean) · [验证报告](lean/FORMALIZATION_REPORT.md)

## 阅读与复现

每个主题的目录保留了原仓库的文件结构。运行命令前，请先进入对应的项目目录。若说明针对压缩包，请先解压并进入指定目录。可从[停车函数的中文证明](preprints/parking-functions/docs/proof_zh.md)或[倍边图的中文说明](preprints/doubled-graphs/README_zh.md)开始。

各稿件的审阅状态与 AI 参与程度不同。计算证书只覆盖文中指定的步骤。引用时请使用相应论文的版本与署名，复用时请查阅各项目的许可说明。
