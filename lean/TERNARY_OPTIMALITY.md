# Sharp bounds for prescribed squares in ternary words

[Paper](../preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [Earlier proofs](TERNARY_SIX_PALINDROMES.md) · [Definitions](MathProblems/TernarySixPalindromes/OptimalThreshold.lean) · [Build instructions](README.md#reproduce)

A ternary word $W$ of length $L$ is admissible if it contains at most six distinct palindromic factors (including the empty word) and every factor of length $m$ with positive period $p$ satisfies $4m<9p$. A square $UU$ consists of two adjacent copies of a **nonempty** word $U$. Unless explicitly stated otherwise, its root length must belong to

$$
\ell_s=\frac{4\cdot 2^s-(-1)^s}{3},\qquad s=0,1,2,\ldots
$$

The first values are 1, 3, 5, 11, 21 and 43. The [manuscript](../preprints/integer-base-expansions/paper1-finite-windows/finite-windows.tex) gives a strict lower bound of $L/128$ for $L\ge64$. The current extension proves **$L\le20|U|$ for all admissible words with $L\ge10$**. The same root satisfies the prescribed length formula.

## Which quantities are optimal?

Write $G(C,N)$ for the assertion that every admissible word with $L\ge N$ contains a prescribed square with $L<C|U|$.

| Fixed parameter | Exact result | Lean source |
| --- | --- | --- |
| Strict integer coefficient 21 | $G(21,N)$ holds exactly for $N\ge10$. This also holds for every integer coefficient above 21. | [`optimal_starting_length`](MathProblems/TernarySixPalindromes/Optimality.lean) |
| Starting length 10 | The least integer coefficient for the strict bound is 21. | [`optimal_integer_constant`](MathProblems/TernarySixPalindromes/Optimality.lean) |
| Starting length 10 | The least coefficient for the nonstrict bound is 20. | [Upper bound](MathProblems/TernarySixPalindromes/OptimalNonstrict.lean) · [Independent check](Specification.lean) |
| Starting length 10 | The strict real coefficients form $(20,\infty)$. The infimum is 20 and there is no minimum. | [`guarantee_real_iff`](MathProblems/TernarySixPalindromes/OptimalReal.lean) |
| Strict coefficient 21, unrestricted roots | The least starting length is 8. | [`arbitrary_guarantee_21_iff`](MathProblems/TernarySixPalindromes/OptimalArbitrary.lean) |

For integer $C$ and $N\le20$, the complete criterion is $N\ge10$ and $C\ge21$. These results leave the region $N>20$, $C<21$ unclassified in general.

## Why the endpoints matter

The [verified counterexamples](MathProblems/TernarySixPalindromes/OptimalCounterexamples.lean) satisfy both word hypotheses. The root lengths in the last column come from intersecting all square-root lengths with the prescribed sequence.

| Word | Length | All square-root lengths | Prescribed lengths present |
| --- | ---: | --- | --- |
| `010120101` | 9 | 2 | None |
| `00120012201200122001` | 20 | 1, 4, 8 | 1 |

The first word rules out every starting threshold at most 9. The second forces equality in $L\le20|U|$, so replacing $\le$ by $<$ fails at 20. With unrestricted roots, the length-seven word `1012010` contains no square, whereas every admissible length-eight word contains one.

## How the proof reaches 20

For lengths 10 through 20, the first ten letters supply a root of length 1, 3 or 5. At lengths 21 through 60, a normalized length-21 block supplies length 3 or 5. Both cases imply the nonstrict bound.

For $L\ge61$, choose $s\ge1$ with $20\ell_s<L\le20\ell_{s+1}$. After decoding and $s$ Thue–Morse desubstitutions, the proof finds a square that lifts to scale $s+1$ or $s+2$. The [odd and even tests](MathProblems/TernarySixPalindromes/OptimalFinite.lean) use binary factors of lengths 13 and 16 respectively. The [transfer lemma](MathProblems/TernarySixPalindromes/OptimalTransfer.lean) rules out two additional kinds of periodic factors at even depth.

The delicate case is $s=2$, where $L>100$ and the interior might have only 15 letters. The two exceptional words `001100101100100` and `110110010110011` each have four occurrences of 10 and equal endpoint bits. The encoded interior has length 79, and equality of the endpoint bits prevents insertions at both outer boundaries simultaneously. The [length estimate](MathProblems/TernarySixPalindromes/OptimalLengths.lean) gives $L\le79+18+1+2=100$, a contradiction. This closes the [nonstrict proof](MathProblems/TernarySixPalindromes/OptimalNonstrict.lean).

## Verification

The Lean extension was prepared with OpenAI Dot against [the previous revision](https://github.com/KevinMaSAI/math-problems/tree/1a056fed3f16683d30a8d34e153d3b0fe47bc0ff). The [independent specification](Specification.lean) uses explicit list concatenation, indexed periodicity and the signed length identity. It tests both strict optima, the nonstrict coefficient 20, the strict real interval and the unrestricted threshold. The previous 215 audit targets remain in the [shared audit](Audit.lean), alongside the 77 additions.

### Independent Windows build

A fresh checkout used the pinned external dependencies and started without any project build artifacts. All 130 proof modules under `MathProblems/` compiled from source, including the 15 new modules.

| Check | Result | Elapsed time |
| --- | --- | ---: |
| `lake build` | Passed with warnings | 1645.98 s |
| `python scripts/check_axioms.py` | 292 declarations passed | 53.98 s |
| `lake env lean Specification.lean` | 34 declarations checked, including 15 for ternary words | 41.70 s |

All reported dependencies were among `propext`, `Classical.choice` and `Quot.sound`. The two checks `nonstrict_twenty_target` and `optimal_nonstrict_target` verify the nonstrict bound and its minimality among natural coefficients at starting length 10.

## Reproduce

From `lean/` with the pinned Lean 4.36.0 toolchain and Mathlib manifest:

```sh
bash scripts/get_cache.sh
python3 -I -B scripts/generate_uniform_cantor_trace.py --check
python3 -I -B scripts/check_ternary_frontiers.py --check
python3 -I -B scripts/check_ternary_threshold_frontier.py --check
python3 -I -B scripts/check_optimal_finite.py
python3 -I -B scripts/check_ternary_optimality_independent.py
lake build
lake env lean Audit.lean
python3 scripts/check_axioms.py
lake env lean Specification.lean
```

The Python checks enumerate short words independently. The Lean proofs establish
coverage of the finite checks and extend them to arbitrary lengths.
See the [independent specification](Specification.lean) for the explicit
list decompositions, indexed periodicity and signed root-length identity.

## Sufficient thresholds for individual scales

The [fixed-scale results](MathProblems/TernarySixPalindromes/OptimalFixedScale.lean) give $8\ell_s+6\cdot2^s+3$ for positive even $s$ and $8\ell_s+6\cdot2^s-1$ for odd $s$. The earlier threshold 33 is better at scale 1. Scales 2, 3 and 4 now have sufficient thresholds 67, 135 and 267. Their individual optimality remains open in this development.
