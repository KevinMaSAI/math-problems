# A uniform rational translation for the Cantor set

The [paper](../preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf)
specifies a rational shift $\tau$ by repeating a [142-digit ternary block](MathProblems/CantorUniformTranslation/Period.lean).
The manuscript states the bound 145 for irrational points of the middle-third Cantor set.
The Lean proof extends it to **all Cantor points**, including rational points and endpoints.
It uses the canonical fractional digits `Real.digits (Int.fract (x + τ)) 3`.

| Result | Lean declaration |
| --- | --- |
| The same rational shift works for every Cantor point | [`explicit_uniform_cap_145_all`](MathProblems/CantorUniformTranslation/Main.lean) |
| A rational point attains 145 | [`rationalWitness_attains`](MathProblems/CantorUniformTranslation/Witness.lean) |
| An irrational point attains 145 | [`exists_irrational_attainment`](MathProblems/CantorUniformTranslation/Witness.lean) |
| Least bound for all points at this fixed shift | [`fixed_shift_cap_iff`](MathProblems/CantorUniformTranslation/Sharpness.lean) |
| Least bound for irrational points at this fixed shift | [`fixed_shift_irrational_cap_iff`](MathProblems/CantorUniformTranslation/Sharpness.lean) |
| Conditional consequence for algebraic irrationals | [`no_algebraic_irrational_cantor_of_unbounded_palindromes`](MathProblems/CantorUniformTranslation/Arithmetic.lean) |

The two optimality theorems characterize every valid cap $k$ by $145 \le k$ for
the **specified** shift. They do not compare different shifts. The [bound 4](CANTOR_PALINDROME.md)
allows a separate choice of Cantor point for each shift. The alternative
construction with bound 847 lies outside this development.

OpenAI Dot prepared the Lean proofs from the [manuscript source](https://github.com/KevinMaSAI/math-problems/blob/9b5715e3e0e867510f2c61d6fe1212248dda8e97/preprints/integer-base-expansions/paper3-cantor-translation/carry-results.tex).
The proofs use the same pinned Lean and Mathlib versions as the three earlier projects.

## Proof

1. [Period](MathProblems/CantorUniformTranslation/Period.lean) stores the
   two manuscript rows as 142 ternary digits and verifies their integer
   value. Scaling the infinite word by 3^142 gives that integer plus the
   original periodic value. No tail is all twos, so the periodic digits
   agree with the canonical real expansion of the resulting rational.
2. [Carry](MathProblems/CantorUniformTranslation/Carry.lean) defines the
   carry at a cut as the floor of the sum of the two suffix values. The shift
   suffix is strictly below one but the Cantor suffix need only be at most
   one. Thus even the input stream consisting entirely of twos is covered.
   The scaled floor identity yields the addition column for the canonical output
   digit directly.
3. [Checker](MathProblems/CantorUniformTranslation/Checker.lean) starts
   with all four pairs of outer carries. A transition checks the two
   mirrored columns for a common output, with the right column's carry
   order reversed. Its inductive invariant retains the actual boundary
   carries of any hypothetical palindrome. At even length the inner
   carries must agree. At odd length the central column must be legal.
4. [Certificate](MathProblems/CantorUniformTranslation/Certificate.lean)
   excludes lengths 124 and 147 in every phase of the 142-period shift.
   The modular reduction transfers those exclusions to every natural
   starting index. The finite computation is validated by Lean's kernel. The 12 certificate
   blocks contain 19,170 state masks (142 × (62 + 73)). Each mask is
   checked for exact equality with the successor list, and the center
   condition is checked even when the final list is nonempty.
5. [Main](MathProblems/CantorUniformTranslation/Main.lean) applies those
   exclusions to the real output. A length-146 palindrome would contain
   a central length-124 palindrome. The existing general trimming
   lemma excludes every length above 145.

Each of the 142 starting phases is checked at both lengths. A nonempty set of
carry pairs can still fail the center condition.

| Length | Empty set | Rejected at center | Accepted |
| --- | ---: | ---: | ---: |
| 124 | 134 | 8 | 0 |
| 147 | 141 | 1 | 0 |

The actual-column theorem and induction extend these finite rejections to
all Cantor points and every starting position.

## Independent verification on Windows

A fresh checkout used Lean 4.36.0 and the nine pinned external dependencies.
It started with no compiled project files. The 21 new proof modules matched the
delivered sources byte for byte. Setup and dependency downloads are excluded.

| Check | Result | Elapsed time |
| --- | --- | ---: |
| Rebuild and compare certificate data | 12 blocks matched | 0.42 s |
| `lake build` | 4,758 jobs completed across four developments | 562.38 s |
| `python scripts/check_axioms.py` | 156 declarations, including 53 for this shift | 27.31 s |
| `lake env lean Specification.lean` | 19 targets, including 8 for this shift | 25.66 s |

The audit allowed only `propext`, `Classical.choice` and `Quot.sound`. The build
emitted import and style warnings, including deprecated names in earlier modules.

## Reproduce

Follow the [build and audit instructions](README.md#reproduce).
From `lean/`, run `python3 -I -B scripts/generate_uniform_cantor_trace.py --check`
to compare all generated certificate modules with the manuscript-derived
trace data. The script is not a proof dependency.
The [raw semantic specification](Specification.lean) independently states
the quantifier order, exact reduced rational, both kinds of witness, both
optimality statements and the arithmetic implication. The
[axiom audit](Audit.lean) includes the core finite computation and analytic
bridge as well as the final theorem.

## Why 145 is attained

[Witness.lean](MathProblems/CantorUniformTranslation/Witness.lean) constructs a rational
Cantor point $x_0$ whose translated fractional digits 94 through 238 form
a palindrome of length 145. The start index in Lean is 93 because indexing
begins at zero. Appending two zero digits and then any Cantor tail $z$
gives $x_0+z/3^{240}$. The translated first 238 digits stay fixed.
Choosing an irrational Cantor tail therefore gives an irrational witness
with the same palindrome.

## Conditional arithmetic consequence

[Arithmetic.lean](MathProblems/CantorUniformTranslation/Arithmetic.lean)
proves that **if** every real algebraic irrational has arbitrarily long
palindromes in its canonical ternary expansion, **then** the Cantor set
contains no algebraic irrational. The premise remains unproved here.
Mahler's problem remains open in this development.
