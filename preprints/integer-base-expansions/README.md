# squares-palindromes-integer-base-expansions
Preprints on squares, palindromes, and integer base expansions by Qiyuan Ma (School of Artificial Intelligence, Shanghai Jiao Tong University).

1. Squares and disjoint repeats in finite windows with few palindromes — `paper1-squares-disjoint-repeats-finite-windows.pdf`, `paper1-finite-windows/`
2. Long powers and palindromes under growing integer multipliers — `paper2-powers-palindromes-growing-multipliers.pdf`, `paper2-multipliers/`
3. A rational translation bounding palindromes on the middle-third Cantor set — `paper3-rational-translation-cantor-set.pdf`, `paper3-cantor-translation/`
4. A factor-entropy threshold for palindromes after rational translation — `paper4-factor-entropy-threshold.pdf`, `paper4-entropy-threshold/`
5. Affine separation of squares and palindromes and a full-dimensional transcendental family — `paper5-affine-separation-transcendental-family.pdf`, `paper5-affine-separation/`

**Lean 4 proof for paper 1.** [Theorem 3.2](paper1-finite-windows/finite-windows.tex) gives a square with root length greater than $L/128$ for $L\ge64$ in a $9/4$-free ternary word with at most six distinct palindromic factors, including the empty word. With the same prescribed root lengths, the [sharp bound](../../lean/TERNARY_OPTIMALITY.md) guarantees a root of length at least $L/20$ for $L\ge10$. The least integer coefficient in the strict inequality is 21 at threshold 10. See the [earlier refinements and infinite-word results](../../lean/TERNARY_SIX_PALINDROMES.md).

**Paper 3 revision (30 November 2026).** [Updated PDF](paper3-rational-translation-cantor-set.pdf), [sharp-cap theorem and proof](paper3-cantor-translation/sharp-cap.tex), and [finite check](paper3-cantor-translation/universal-cap-four.js). For each real shift there is a Cantor point (depending on the shift) with ternary palindrome cap 4. Cap 3 fails for a specific rational shift. This does not change the quantifiers of the earlier uniform-translation result.

**Lean 4 proofs for paper 3**

- [One shift for all points](../../lean/CANTOR_UNIFORM_TRANSLATION.md). The manuscript states the bound 145 for irrational Cantor points. The [formal proof](../../lean/MathProblems/CantorUniformTranslation/Main.lean) covers all Cantor points. Both rational and irrational inputs attain 145 for this fixed shift.
- [One point for each shift](../../lean/CANTOR_PALINDROME.md). The [formal proof](../../lean/MathProblems/CantorPalindrome/Main.lean) gives the optimal bound 4, rational witnesses and the 13-digit obstruction.

To run the original finite check from the repository root, use `node preprints/integer-base-expansions/paper3-cantor-translation/universal-cap-four.js`.
