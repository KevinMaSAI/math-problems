# Long squares in ternary words with at most six palindromes

[Paper, Theorem 3.2 on page 10](../preprints/integer-base-expansions/paper1-squares-disjoint-repeats-finite-windows.pdf) · [Manuscript source](../preprints/integer-base-expansions/paper1-finite-windows/finite-windows.tex) · [Build and audit](README.md#reproduce)

Let $W$ be a word of length $L$ over three letters. Assume it has at most six distinct palindromic factors, including the empty word. For every contiguous factor of length $m$ and every positive period $p$ of that factor, require $4m < 9p$. This excludes equality at exponent $9/4$.

The [definitions](MathProblems/TernarySixPalindromes/Basic.lean) count each palindrome once. A square is a contiguous block $UU$ with $U$ nonempty. Its root length is $|U|$, half the length of the square. In every row below, the same root satisfies the strict bound and has length

$$
\ell_s = \frac{4\cdot 2^s - (-1)^s}{3},\qquad s\ge 0.
$$

| Sufficient word length | Guaranteed root length | Lean theorem |
| --- | --- | --- |
| $L \ge 64$ | Greater than $L/128$ | [`proportional_square_explicit`](MathProblems/TernarySixPalindromes/Main.lean) |
| $L \ge 48$ | Greater than $L/96$ | [`proportional_square_96`](MathProblems/TernarySixPalindromes/ImprovedBound.lean) |
| $L \ge 19$ | Greater than $L/93$ | [`proportional_square_93_from_19`](MathProblems/TernarySixPalindromes/ImprovedBound.lean) |
| $L \ge 19$ | Greater than $L/57$ | [`proportional_square_57`](MathProblems/TernarySixPalindromes/SharperBound.lean) |
| **$L \ge 19$** | **Greater than $L/33$** | [`proportional_square_33`](MathProblems/TernarySixPalindromes/NineBitBound.lean) |

The first row is the manuscript result. The other rows are earlier refinements.
The [optimality extension](TERNARY_OPTIMALITY.md) lowers the threshold to 10
and proves $L\le20|U|$ for the same prescribed lengths. It establishes the
least threshold for the strict coefficients 21 and 33, and the least integer
strict coefficient at threshold 10.

## Prescribed scales

The first root lengths are 1, 3, 5, 11, 21 and 43. For each prescribed $s$, a sufficiently long admissible word contains a square with root length **exactly** $\ell_s$.

- [Scale zero](MathProblems/TernarySixPalindromes/ImprovedBound.lean) is guaranteed for $L \ge 19$ by a doubled letter.
- [Every positive scale](MathProblems/TernarySixPalindromes/NineBitBound.lean) is guaranteed when $L+3 \ge 18\cdot 2^s$. For example, every admissible word of length at least 69 contains a square of root length 5.
- For [one-sided infinite words](MathProblems/TernarySixPalindromes/Infinite.lean) with the same restrictions, every prescribed scale occurs arbitrarily late, so square-root lengths are unbounded.

## How the stronger bound follows

1. **Reduce the alphabet.** A [checked prefix search](MathProblems/TernarySixPalindromes/CertificateCheck.lean) rules out length-19 counterexamples to the structural lemma. The empty word, the three letters and two distinct doubled letters already exhaust the catalogue. The [run structure](MathProblems/TernarySixPalindromes/RunStructure.lean) forces a cyclic order after relabeling. Trimming at most one symbol at each end leaves a binary word encoded by inserting 2 at each 10. If its decoded length is $n$, then $2L \le 3n+4$.
2. **Descend through the Thue–Morse morphism.** [Six forbidden patterns](MathProblems/TernarySixPalindromes/ForbiddenPatterns.lean) suffice to prove the [pair alignment](MathProblems/TernarySixPalindromes/Desubstitution.lean) at each depth. After $s$ steps the [remaining word](MathProblems/TernarySixPalindromes/Descent.lean) has length $m$ with $n+4 \le 2^s(m+4)$.
3. **Find an adjacent square.** If $s\ge 1$ and $L+3\ge 18\cdot 2^s$, the two inequalities imply $m\ge 9$. A [kernel check of all 512 binary words of length nine](MathProblems/TernarySixPalindromes/NineBitBound.lean) shows that every one avoiding the six patterns has 1010 in its Thue–Morse image. Lifting this square and applying the [insertion encoding](MathProblems/TernarySixPalindromes/Encoding.lean) preserves adjacency and gives the [exact root length](MathProblems/TernarySixPalindromes/RootLength.lean).
4. **Choose the scale.** For $L\ge 33$, choose $s\ge 1$ with $18\cdot 2^s\le L+3<36\cdot 2^s$. The root formula gives $33\ell_s\ge44\cdot2^s-11\ge36\cdot2^s-3>L$. For $19\le L<33$, use a doubled letter.

## Verification

The Lean proofs were prepared with OpenAI Dot from [this revision](https://github.com/KevinMaSAI/math-problems/tree/512d518b7ab9ef66897f68eb13bb5c0382170733/preprints/integer-base-expansions/paper1-finite-windows). The [independent specification](Specification.lean) uses explicit concatenation and indexed equality to check the original theorem, the 48 and 19 thresholds with their respective constants, and the positive-scale guarantee.

The [reduced search](scripts/check_ternary_frontiers.py) has 2,502 surviving nonempty prefixes across all levels and no counterexample at length 19. A separate full enumeration gives 780 admissible words of length 19. Lean checks the generated transitions and proves that every potential counterexample would survive the pruning rules.

To compare the generated files without rewriting them, run the following command from `lean/`.

```sh
python3 -I -B scripts/check_ternary_frontiers.py --check
```

### Windows build before the optimality extension

An isolated checkout used Lean 4.36.0, the nine pinned external dependencies and no precompiled project modules. The 26 new proof modules matched the delivered sources byte for byte. The build emitted style, module-import and deprecation warnings.

| Check | Result | Time excluding dependency setup |
| --- | --- | ---: |
| `lake build` | 4,812 jobs completed across five projects | 880.50 s |
| `python scripts/check_axioms.py` | 215 declarations, including 59 for this development | 28.35 s |
| `lake env lean Specification.lean` | 24 checked statements, including 5 for this development | 31.12 s |

The [audit](Audit.lean) allowed only `propext`, `Classical.choice` and `Quot.sound`.
A separate finite check enumerated all 561,156 admissible words of lengths 19 through 96. Each had a square of the stated root length for some scale satisfying the strict bound. The Lean theorems cover arbitrarily long finite words.
