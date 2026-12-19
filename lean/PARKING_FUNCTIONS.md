# Maximizing comparison patterns of parking functions

This project formalizes the classification in Theorem 1.1 of Qiyuan Ma’s
[preprint](../preprints/parking-functions/paper.pdf) on Problem 54 of Cruz et al.
The proof holds for every positive integer $n$.

A parking function is a list of $n$ preferences in $1, 2, \ldots, n$ whose sorted
entries satisfy $b_i \le i$ at every one-based position $i$. Record each
adjacent comparison as A (ascent), D (descent) or T (tie). Each resulting
word of length $n-1$ defines a class of parking functions.

| Length | All words with maximum class size |
| --- | --- |
| 1 | The empty word |
| 2 | A, D and T, each of size one |
| Odd, at least 3 | The alternating word beginning with A |
| Even, at least 4 | Both alternating words |

For example, when $n=4$, ADA and DAD each have 17 members. When $n=5$,
ADAD is the unique maximizer, with 120 members. The [main theorem](MathProblems/ParkingFunctions/Main.lean)
classifies all maximizers, and `maximum_value` identifies the maximum with
the ascent-first alternating class size. The separate subset recurrence for
computing the maximum remains outside the formalization.

## Verification

Follow the [build and audit instructions](README.md#reproduce) for Bash or PowerShell.
The [axiom audit](Audit.lean) covers 42 parking-function declarations and
114 from the other three developments. The [independent specification](Specification.lean)
checks the classification, both exceptional lengths and the maximum-value
identity using [a separate count](MathProblems/ParkingFunctions/SpecificationBridge.lean)
of functions from `Fin n` to `Fin n`.

The Lean development was prepared with OpenAI Dot from [this manuscript revision](https://github.com/KevinMaSAI/math-problems/tree/54313ce603d16cf37ddbd12db670d7a6906624e7/preprints/parking-functions).

The following timings cover the three projects at the [parking-function release](https://github.com/KevinMaSAI/math-problems/tree/9b5715e3e0e867510f2c61d6fe1212248dda8e97/lean). The Windows checkout used Lean 4.36.0 and pinned Mathlib dependencies. It started with no compiled project files.

| Local check | Result | Time |
| --- | --- | --- |
| `lake build` | 4,604 jobs completed | 260.96 s |
| `python scripts/check_axioms.py` | 103 declarations passed | 12.95 s |
| `lake env lean Specification.lean` | All three specifications passed | 12.51 s |

These timings exclude dependency setup. The build produced warnings about
module imports, unused tactics and deprecated names. The main classification
depends only on `propext`, `Classical.choice` and `Quot.sound`.

The original [Python verifiers](../preprints/parking-functions/proof_artifacts/)
provide finite regression tests. Lean proves the result by induction.

## Why the last step suffices

Each injection sends a whole comparison class into one fixed target class.
Removing ties reduces the number of T symbols. Once no ties remain, reversing
the directions in a suitable prefix reduces the number of adjacent equal signs.
Class size never decreases. At the first alternating target, a parking function
outside the image makes the last inequality strict. This proves strict domination
of every nonalternating class for $n \ge 3$ without requiring strictness at every
intermediate step. The [odd case](MathProblems/ParkingFunctions/OddDirection.lean)
then separates the two alternating directions, while [reversal](MathProblems/ParkingFunctions/EvenDirection.lean)
gives a bijection in the even case.

## Proof map

- [`Basic`](MathProblems/ParkingFunctions/Basic.lean), [`Closure`](MathProblems/ParkingFunctions/Closure.lean), [`Cardinality`](MathProblems/ParkingFunctions/Cardinality.lean): actual positive preferences and
  threshold counts, equivalence with the sorted criterion, exact finite
  classes, and cardinality comparison via injections and missing images.
- [`WordOps`](MathProblems/ParkingFunctions/WordOps.lean), [`Rotation`](MathProblems/ParkingFunctions/Rotation.lean), [`EvenRepair`](MathProblems/ParkingFunctions/EvenRepair.lean), [`EvenBinary`](MathProblems/ParkingFunctions/EvenBinary.lean), [`OddRepair`](MathProblems/ParkingFunctions/OddRepair.lean):
  adjacent encoding and list operations, parity-dependent prefix
  transforms, inverse maps, and strictness at alternating targets.
- [`BinaryReduction`](MathProblems/ParkingFunctions/BinaryReduction.lean): the first repeated-direction defect disappears
  and the other defects are unchanged.
- [`TieSplit`](MathProblems/ParkingFunctions/TieSplit.lean), [`TieLocal`](MathProblems/ParkingFunctions/TieLocal.lean), [`TieLift`](MathProblems/ParkingFunctions/TieLift.lean), [`TieElimination`](MathProblems/ParkingFunctions/TieElimination.lean): cut at the
  rightmost tie and apply the increment, Phi, or Psi. The target word
  depends only on the source encoding, and exactly one tie disappears.
- [`Witness`](MathProblems/ParkingFunctions/Witness.lean), [`OddDirection`](MathProblems/ParkingFunctions/OddDirection.lean), [`EvenDirection`](MathProblems/ParkingFunctions/EvenDirection.lean): alternating parking and
  permutation witnesses, strict preference for ascent first at odd
  lengths, and a reversal bijection at even lengths.
- [`ClassificationCore`](MathProblems/ParkingFunctions/ClassificationCore.lean), [`SmallCases`](MathProblems/ParkingFunctions/SmallCases.lean), [`Main`](MathProblems/ParkingFunctions/Main.lean), [`Maximum`](MathProblems/ParkingFunctions/Maximum.lean):
  well-founded domination by an alternating class, both exceptional
  lengths, the full equality classification, and the maximum value.
- [`SpecificationBridge`](MathProblems/ParkingFunctions/SpecificationBridge.lean) independently counts finite functions with
  values in `Fin n`, uses the nondecreasing rearrangement criterion
  and a zip-based adjacent comparison encoding, and proves equality
  with the list class counts used internally.
