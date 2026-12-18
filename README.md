# Math Problems

**English** · [中文](README_zh.md)

A collection of **12 mathematical preprints in 8 problem families** curated by [Qiyuan Ma](https://orcid.org/0009-0000-9532-0821), with LaTeX sources, proof notes and computational checks.

[Research overview (PDF)](overview.pdf) · [Manuscripts and supporting files](CONTENTS.md) · [History and provenance](history.md) · [Lean 4](lean/)

## Browse by problem

| Project | Question or scope | Paper |
| --- | --- | --- |
| [Doubled graphs](preprints/doubled-graphs/) | Locally irregular edge colourings for subcubic graphs. The general conjecture remains open. | [PDF](preprints/doubled-graphs/paper.pdf) |
| [Parking functions](preprints/parking-functions/) | Which adjacent comparison patterns occur most often? | [PDF](preprints/parking-functions/paper.pdf) |
| [Symmetric unitary bases](preprints/symmetric-unitaries/) | Constructions in odd dimensions from 3 through 67. The general odd case remains open. | [PDF](preprints/symmetric-unitaries/paper/paper.pdf) · [Lean 4 (n=5)](lean/MathProblems/SymmetricUnitaryFive/Main.lean) |
| [Lie subalgebras](preprints/lie-subalgebra/) | A proposed presentation for the subalgebra in Tao’s question. | [PDF](preprints/lie-subalgebra/paper/paper.pdf) |
| [Set partitions](preprints/threshold-four/) | Simple negative zeros when counting blocks of size at least four. | [PDF](preprints/threshold-four/threshold4_paper.pdf) |
| [Balanced binary arrays](preprints/balanced-arrays/) | Real zeros for four columns, with at most two ones per row. | [PDF](preprints/balanced-arrays/balanced_arrays_u24_paper.pdf) |
| [Long cycles](preprints/long-cycles/) | A candidate proof of real-rootedness and interlacing for excedance polynomials. | [PDF](preprints/long-cycles/Long-Cycle-Excedance-Preprint.pdf) |
| [Integer-base expansions](preprints/integer-base-expansions/) | Squares, palindromes, rational translations and factor entropy. | [1](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [2](preprints/integer-base-expansions/paper2-powers-palindromes-growing-multipliers.pdf) · [3](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [4](preprints/integer-base-expansions/paper4-factor-entropy-threshold.pdf) · [5](preprints/integer-base-expansions/paper5-affine-separation-transcendental-family.pdf) |

## Lean 4 formalization

The 15 matrices in [Section 3 of the paper](preprints/symmetric-unitaries/paper/paper.pdf) form an **orthogonal basis of the space of complex symmetric 5 × 5 matrices**. Lean verifies that each matrix is symmetric and unitary, checks all 225 trace inner products, and proves linear independence and spanning over ℂ.

The formalization covers the explicit construction at $n=5$. The interval computations for other odd dimensions and the mixed-unitary rank corollary remain outside its scope.

[Main theorem](lean/MathProblems/SymmetricUnitaryFive/Main.lean) · [Reproduce locally](lean/README.md) · [Axiom audit](lean/Audit.lean) · [Verification report](lean/FORMALIZATION_REPORT.md) · [GitHub Actions](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml)

## Reading and reproducing the work

Each [project directory](preprints/) keeps its original layout. Start in that directory when following its README. For instructions that refer to an archive, unpack it first and enter the indicated folder.

These are research drafts at different stages of review. The [manuscript guide](CONTENTS.md) links to the available checks and disclosures about AI assistance. A successful computation verifies only the specified steps.

Please cite the individual manuscript and version. Each project retains its own attribution and licensing terms.
