# Math Problems

**English** · [中文](README_zh.md)

A collection of **12 mathematical preprints in 8 problem families** curated by [Qiyuan Ma](https://orcid.org/0009-0000-9532-0821), with LaTeX sources, proof notes and computational checks.

[Research overview (PDF)](overview.pdf) · [Manuscripts and supporting files](CONTENTS.md) · [History and provenance](history.md) · [Lean 4](lean/)

## Browse by problem

| Project | Question or scope | Paper |
| --- | --- | --- |
| [Doubled graphs](preprints/doubled-graphs/) | Locally irregular edge colourings for subcubic graphs. The general conjecture remains open. | [PDF](preprints/doubled-graphs/paper.pdf) |
| [Parking functions](preprints/parking-functions/) | Which adjacent comparison patterns occur most often? | [PDF](preprints/parking-functions/paper.pdf) · [Lean 4](lean/MathProblems/ParkingFunctions/Main.lean) |
| [Symmetric unitary bases](preprints/symmetric-unitaries/) | Constructions in odd dimensions from 3 through 67. The general odd case remains open. | [PDF](preprints/symmetric-unitaries/paper/paper.pdf) · [Lean 4 (n=5)](lean/MathProblems/SymmetricUnitaryFive/Main.lean) |
| [Lie subalgebras](preprints/lie-subalgebra/) | A proposed presentation for the subalgebra in Tao’s question. | [PDF](preprints/lie-subalgebra/paper/paper.pdf) |
| [Set partitions](preprints/threshold-four/) | Simple negative zeros when counting blocks of size at least four. | [PDF](preprints/threshold-four/threshold4_paper.pdf) |
| [Balanced binary arrays](preprints/balanced-arrays/) | Real zeros for four columns, with at most two ones per row. | [PDF](preprints/balanced-arrays/balanced_arrays_u24_paper.pdf) |
| [Long cycles](preprints/long-cycles/) | A candidate proof of real-rootedness and interlacing for excedance polynomials. | [PDF](preprints/long-cycles/Long-Cycle-Excedance-Preprint.pdf) |
| [Integer-base expansions](preprints/integer-base-expansions/) | Squares, palindromes, rational translations and factor entropy. | [1](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [2](preprints/integer-base-expansions/paper2-powers-palindromes-growing-multipliers.pdf) · [3](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [4](preprints/integer-base-expansions/paper4-factor-entropy-threshold.pdf) · [5](preprints/integer-base-expansions/paper5-affine-separation-transcendental-family.pdf) · [Lean 4 (paper 3)](lean/MathProblems/CantorPalindrome/Main.lean) |

## Lean 4 formalizations

[Build locally](lean/README.md) · [Axiom audit of 103 declarations](lean/Audit.lean) · [Independent statements](lean/Specification.lean) · [GitHub Actions](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml)

### Largest adjacent-comparison classes of parking functions

Record each adjacent pair as an ascent (A), descent (D) or tie (T). Which patterns occur most often? Lean proves the complete classification for every positive length.

| Length of the parking function | All maximizing patterns |
| --- | --- |
| 1 | The empty word |
| 2 | A, D and T, with one parking function each |
| Odd $n \ge 3$ | Only the alternating word starting with A, such as ADAD for $n=5$ |
| Even $n \ge 4$ | Both alternating words, such as ADA and DAD for $n=4$ |

The maximum equals the size of the ascent-first alternating class. The paper's subset recurrence for computing that size remains outside the formalization.

[Paper](preprints/parking-functions/paper.pdf) · [Main theorem](lean/MathProblems/ParkingFunctions/Main.lean) · [Proof guide](lean/PARKING_FUNCTIONS.md)

### Sharp palindrome bound for Cantor translations

For every real shift $\tau$, one can choose a point $x$ in the middle-third Cantor set so that the canonical ternary fractional digits of $x+\tau$ contain no palindrome longer than **4**. A rational shift admits a rational choice of $x$.

The bound is sharp. For $\tau=3^{-13}$, every Cantor point gives a palindrome of length 4 or 5 within the first 13 fractional digits.

The paper also gives a single rational shift with bound 145 for every **irrational** Cantor point. That separate result is outside this formalization.

[Paper](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [Main theorem](lean/MathProblems/CantorPalindrome/Main.lean) · [Sharpness proof](lean/MathProblems/CantorPalindrome/Sharpness.lean) · [Proof guide](lean/CANTOR_PALINDROME.md)

### Symmetric unitary basis in dimension five

The 15 matrices in [Section 3 of the paper](preprints/symmetric-unitaries/paper/paper.pdf) form an orthogonal basis of the space of complex symmetric 5 × 5 matrices. Lean verifies symmetry, both unitary identities, all 225 trace inner products, linear independence and spanning over ℂ. The proof covers the explicit construction at $n=5$.

[Main theorem](lean/MathProblems/SymmetricUnitaryFive/Main.lean) · [Verification report](lean/FORMALIZATION_REPORT.md)

## Reading and reproducing the work

Each [project directory](preprints/) keeps its original layout. Start in that directory when following its README. For instructions that refer to an archive, unpack it first and enter the indicated folder.

These are research drafts at different stages of review. The [manuscript guide](CONTENTS.md) links to the available checks and disclosures about AI assistance. A successful computation verifies only the specified steps.

Please cite the individual manuscript and version. Each project retains its own attribution and licensing terms.
