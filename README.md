# Math Problems

**English** · [中文](README_zh.md)

A collection of **13 mathematical preprints in 9 problem families** curated by [Qiyuan Ma](https://orcid.org/0009-0000-9532-0821), with LaTeX sources, proof notes and computational checks.

[Research overview (PDF)](overview.pdf) · [Manuscripts and supporting files](CONTENTS.md) · [History and provenance](history.md) · [Lean 4](lean/)

## Browse by problem

| Project | Question or scope | Paper |
| --- | --- | --- |
| [Doubled graphs](preprints/doubled-graphs/) | Locally irregular edge colourings for subcubic graphs and a complement construction for unbounded degrees. | [PDF](preprints/doubled-graphs/paper.pdf) · [Lean 4 (D4)](lean/DOUBLED_GRAPHS.md) |
| [Parking functions](preprints/parking-functions/) | Which adjacent comparison patterns occur most often? | [PDF](preprints/parking-functions/paper.pdf) · [Lean 4](lean/MathProblems/ParkingFunctions/Main.lean) |
| [Symmetric unitary bases](preprints/symmetric-unitaries/) | Constructions in odd dimensions from 3 through 67. The general odd case remains open. | [PDF](preprints/symmetric-unitaries/paper/paper.pdf) · [Lean 4 (reduction, n=3 and n=5)](lean/SYMMETRIC_UNITARY_REDUCTION.md) |
| [Lie subalgebras](preprints/lie-subalgebra/) | A proposed presentation for the subalgebra in Tao’s question. | [PDF](preprints/lie-subalgebra/paper/paper.pdf) |
| [Set partitions](preprints/threshold-four/) | Simple negative zeros when counting blocks of size at least four. | [PDF](preprints/threshold-four/threshold4_paper.pdf) |
| [Balanced binary arrays](preprints/balanced-arrays/) | Real zeros for four columns, with at most two ones per row. | [PDF](preprints/balanced-arrays/balanced_arrays_u24_paper.pdf) |
| [Long cycles](preprints/long-cycles/) | A candidate proof of real-rootedness and interlacing for excedance polynomials. | [PDF](preprints/long-cycles/Long-Cycle-Excedance-Preprint.pdf) |
| [Integer-base expansions](preprints/integer-base-expansions/) | Squares, palindromes, rational translations and factor entropy. | [1](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [2](preprints/integer-base-expansions/paper2-powers-palindromes-growing-multipliers.pdf) · [3](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) · [4](preprints/integer-base-expansions/paper4-factor-entropy-threshold.pdf) · [5](preprints/integer-base-expansions/paper5-affine-separation-transcendental-family.pdf) · [Squares](lean/TERNARY_OPTIMALITY.md) · [Bound 4](lean/MathProblems/CantorPalindrome/Main.lean) · [Bound 145](lean/MathProblems/CantorUniformTranslation/Main.lean) |
| [Five factorials](preprints/five-factorials/) | Finiteness of integer shifts taking five factorials to squares. | [PDF](preprints/five-factorials/five-factorials.pdf) |

## Lean 4 formalizations

[Build locally](lean/README.md) · [Axiom audit of 521 declarations](lean/Audit.lean) · [Independent statements](lean/Specification.lean) · [GitHub Actions](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml)

### Doubled graphs and a family of nonregular graphs

Start with a cycle on vertices $0,\ldots,2k$, add the chord joining 0 to 2, and take the complement $G_k$. **For every integer $k\ge 2$, the doubled graph $2G_k$ admits a locally irregular red–blue edge colouring.** Each edge has two copies. In each colour, the endpoints of every edge of that colour have different degrees in that colour.

The [manuscript](preprints/doubled-graphs/paper.pdf) treats odd $k\ge 3$. The Lean proof adds a five-vertex colouring for $k=2$. Together with the seven-vertex case, it starts both induction chains. The D4 lift replaces one edge in the complement with a five-edge path, taking $k$ to $k+2$ while preserving the blue-degree inequality needed for the next step.

The proof also gives the graph sizes, degrees and connectivity, a five-cycle obstruction to one extension rule, and a parity obstruction for partitions when $k$ is odd. The full subcubic theorem and the unrestricted conjecture are outside the scope of this formalization.

[D4 lift](lean/MathProblems/DoubledGraphs/LiftTheorem.lean) · [All integers $k\ge2$](lean/MathProblems/DoubledGraphs/FamilyInduction.lean) · [Partitions](lean/MathProblems/DoubledGraphs/Partition.lean) · [Proof and verification](lean/DOUBLED_GRAPHS.md)

### Sharp bounds for squares in ternary words

Let $W$ be a ternary word of length $L$ with at most six distinct palindromic factors, including the empty word. Every contiguous factor of length $m$ and positive period $p$ must satisfy $4m<9p$.

**For $L\ge 10$, some adjacent square $UU$ satisfies $L\le 20|U|$.** The nonempty root has a prescribed length $\ell_s=(4\cdot 2^s-(-1)^s)/3$ from the sequence $1,3,5,11,21,43,\ldots$. This strengthens [Theorem 3.2 of the paper](preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf), which gives $L<128|U|$ for $L\ge 64$.

- **Starting length.** For the strict bound $L<21|U|$, the least threshold is **10**. The admissible word `010120101` has only squares of root length 2, which is absent from the sequence.
- **Coefficient.** At starting length 10, the least nonstrict coefficient is **20**. The admissible word `00120012201200122001` has square-root lengths 1, 4 and 8. Only 1 is prescribed, giving equality. Thus $L<C|U|$ works exactly for $C>20$, and the least integer coefficient is **21**.

With unrestricted roots, the least threshold at strict coefficient 21 is [8](lean/MathProblems/TernarySixPalindromes/OptimalArbitrary.lean).

[Optimality](lean/MathProblems/TernarySixPalindromes/Optimality.lean) · [Nonstrict bound](lean/MathProblems/TernarySixPalindromes/OptimalNonstrict.lean) · [Counterexamples](lean/MathProblems/TernarySixPalindromes/OptimalCounterexamples.lean) · [Proof and reproduction](lean/TERNARY_OPTIMALITY.md) · [Earlier bounds and infinite words](lean/TERNARY_SIX_PALINDROMES.md)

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

### Cantor translations and ternary palindromes

Two results in [the same paper](preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf) concern contiguous palindromes in the canonical ternary fractional digits of $x+\tau$. The bounds depend on how the shift $\tau$ and the Cantor point $x$ are chosen.

**One shift for every point.** The paper gives a rational shift $\tau$ with a 142-digit repeating block and proves the bound **145** for irrational points of the middle-third Cantor set. Lean extends it to every Cantor point, including rational points and endpoints.

For this shift, both a rational and an irrational Cantor point produce a palindrome spanning fractional digits 94 through 238. Thus 145 is the least bound for this particular shift, even on irrational inputs alone. The proof leaves open whether a different rational shift can give a smaller uniform bound.

Lean also verifies a [conditional implication](lean/MathProblems/CantorUniformTranslation/Arithmetic.lean). If every real algebraic irrational has arbitrarily long palindromes in its canonical ternary expansion, the Cantor set contains no algebraic irrational. The premise remains unproved.

[Uniform bound](lean/MathProblems/CantorUniformTranslation/Main.lean) · [Witnesses](lean/MathProblems/CantorUniformTranslation/Witness.lean) · [Fixed-shift optimality](lean/MathProblems/CantorUniformTranslation/Sharpness.lean) · [Proof guide](lean/CANTOR_UNIFORM_TRANSLATION.md)

**One point for each shift.** For every real $\tau$, one can choose a Cantor point $x$ so that palindrome lengths are at most **4**. A rational shift admits a rational witness. At $\tau=3^{-13}$, every Cantor point produces a palindrome of length 4 or 5 within the first 13 fractional digits, so 4 is optimal.

[Bound 4](lean/MathProblems/CantorPalindrome/Main.lean) · [Sharpness proof](lean/MathProblems/CantorPalindrome/Sharpness.lean) · [Proof guide](lean/CANTOR_PALINDROME.md)

### Symmetric unitary bases in odd dimensions

For the construction in [Section 2](preprints/symmetric-unitaries/paper/paper.pdf), Lean proves a reduction valid in **every positive odd dimension**, including composite dimensions. Given even spectra of unit modulus, the matrices form an orthogonal basis of the complex symmetric matrices if and only if the scalar equations $E_{ij}=0$ hold for all $i<j$. This leaves $(n^2-1)/4$ real equations after phase normalization.

- **Dimension 3.** [Exact radical parameters](lean/MathProblems/SymmetricUnitaryReduction/ExplicitThree.lean) satisfy the single complex equation. The [general theorem](lean/MathProblems/SymmetricUnitaryReduction/Basis.lean) yields [six symmetric unitaries](lean/MathProblems/SymmetricUnitaryReduction/ThreeBasis.lean) with trace Gram matrix $3I_6$.
- **Dimension 5.** The [15 previously verified matrices](lean/MathProblems/SymmetricUnitaryFive/Main.lean) agree [entry by entry](lean/MathProblems/SymmetricUnitaryReduction/BridgeFive.lean) with the general construction after reindexing. Their 225 trace inner products give the scalar equations.

The reduction leaves the existence of solutions for arbitrary odd $n$ open. The manuscript's interval certificates through dimension 67 are outside this formalization.

[Proof and extensions](lean/SYMMETRIC_UNITARY_REDUCTION.md) · [Orthogonality criterion](lean/MathProblems/SymmetricUnitaryReduction/Orthogonality.lean) · [Dimension-five report](lean/FORMALIZATION_REPORT.md)

## Reading and reproducing the work

Each [project directory](preprints/) keeps its original layout. Start in that directory when following its README. For instructions that refer to an archive, unpack it first and enter the indicated folder.

These are research drafts at different stages of review. The [manuscript guide](CONTENTS.md) links to the available checks and disclosures about AI assistance. A successful computation verifies only the specified steps.

Please cite the individual manuscript and version. Each project retains its own attribution and licensing terms.
