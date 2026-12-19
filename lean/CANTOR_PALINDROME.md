# Sharp palindrome bound for translations of the middle-third Cantor set

This project formalizes [the sharp bound theorem](../preprints/integer-base-expansions/paper3-cantor-translation/sharp-cap.tex)
in Qiyuan Ma’s [paper](../preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf). The proof uses Mathlib’s `cantorSet`,
`Int.fract` and `Real.digits`. The source revision is [`527750e`](https://github.com/KevinMaSAI/math-problems/tree/527750e27f252e858e4d1c4d76c9ce34e577cac3).

## Two different choices of shift and point

| Bound | What is chosen first? | What follows? | Lean status |
| --- | --- | --- | --- |
| **4** | Any real shift $\tau$ | There exists a Cantor point $x$ for which every palindromic factor of the canonical ternary fractional digits of $x+\tau$ has length at most 4. | [Proved, including optimality](MathProblems/CantorPalindrome/Main.lean) |
| **145** | A single rational shift chosen in the [paper](../preprints/integer-base-expansions/paper3-cantor-translation/carry-results.tex) | Every Cantor point satisfies the bound. The manuscript states it for irrational points. | [Proved for all points, with fixed-shift optimality](CANTOR_UNIFORM_TRANSLATION.md) |

For the bound 4, a rational shift admits a rational witness. At $\tau=3^{-13}$,
the [sharpness theorem](MathProblems/CantorPalindrome/Sharpness.lean) shows that every Cantor point,
including the endpoints, produces a palindrome of length 4 or 5 within the first 13
fractional digits. Hence `UniversalCap k` holds exactly when $k \ge 4$.

## Verification

Follow the [Bash or PowerShell instructions](README.md#reproduce).
The shared [audit](Audit.lean) covers 381 declarations, including 29 in
`CantorPalindrome`. The [independent specification](Specification.lean)
checks all five exported targets using the standard Cantor set and
canonical ternary fractional digits.

The Lean sources were prepared with OpenAI Dot and independently rebuilt
on Windows. The [certificate](MathProblems/CantorPalindrome/Certificates/Verified.lean)
checks 566 nonempty sets and 1,698 successor inclusions. An independent
enumeration also checked all 16,384 prefix and carry combinations used
for sharpness. Lean checks the finite computations inside the proof.

## Proof organization

- `Basic` defines canonical fractional digits and contiguous palindromes. Trimming reduces the upper bound to exclusion of lengths 5 and 6.
- `Automaton` checks the additive column equation and keeps a bounded
  reverse-order suffix. `PathSoundness` ties the suffix to its precise stream
  positions and rules out every occurrence of a forbidden window.
- `CertificateChecker` proves that a closed family of nonempty subsets
  guarantees a valid run for every finite input. For each digit, every state
  in the certified successor set must be reachable from the current set.
- `Certificates` kernel-checks the concrete finite family.
  `AutomatonPath` associates every reachable endpoint with a valid finite
  history. `InfinitePath` then uses König's lemma to obtain one coherent run.
- `Reconstruction` telescopes the carry equation by exact prefix scaling.
  At any cut the palindrome-avoiding output has a tail strictly below 1,
  so its scaled floors recover precisely the canonical digits. This handles
  negative shifts and integer offsets. No restriction is placed on terminal
  strings of twos in the *input* Cantor representation.
- `PeriodicPath` repeats an actual labeled path between equal states at equal
  phases of a periodic shift. `RationalDigits` derives periodicity from
  rational remainders, and constructs a rational value of each periodic
  digit stream by an exact block-value fixed point.
- `Sharpness` independently enumerates all 8,192 binary prefixes and both
  terminal carries. It formally proves that a block computed this way is
  the first 13 **canonical** digits at shift `1/3^13`, including for Cantor
  points whose tails are all twos.
- `Main` establishes the upper bound, rational witness, and least-bound
  characterization. It uses the same sharp obstruction for all `k < 4`.

## Regenerating the certificate

```sh
python3 scripts/generate_cantor_certificate.py
```

The generator reproduces the 1,210-set search and prunes the family to 566 sets.
Lean checks the generated data and proves that the checks imply the required
mathematical statements. Rebuilding the proofs requires neither Python-generated
updates to the tables nor execution of the manuscript’s JavaScript verifier.
