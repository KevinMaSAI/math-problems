# Lean 4 proofs for Math Problems

All seven formalizations are available through `import MathProblems` with Lean and Mathlib 4.36.0.

| Result | Theorem | Guide |
| --- | --- | --- |
| D4 complement-path lift and the doubled graphs $2G_k$ for every $k\ge 2$ | [`complement_path_lift`](MathProblems/DoubledGraphs/LiftTheorem.lean) · [`family_all_with_interface`](MathProblems/DoubledGraphs/FamilyInduction.lean) | [Construction and obstructions](DOUBLED_GRAPHS.md) |
| Prescribed squares in ternary words with at most six palindromes | [`optimal_parameters`](MathProblems/TernarySixPalindromes/Optimality.lean) | [Sharp bounds](TERNARY_OPTIMALITY.md) · [Earlier results](TERNARY_SIX_PALINDROMES.md) |
| Bound 145 for one rational shift and all Cantor points | [`explicit_uniform_cap_145_all`](MathProblems/CantorUniformTranslation/Main.lean) | [Proof and certificate](CANTOR_UNIFORM_TRANSLATION.md) |
| Parking functions and maximizing comparison patterns | [`maximizing_encoding_iff`](MathProblems/ParkingFunctions/Main.lean) | [Classification and proof](PARKING_FUNCTIONS.md) |
| Bound 4 with a Cantor point chosen for each shift | [`sharp_palindrome_cap`](MathProblems/CantorPalindrome/Main.lean) | [Proof and certificate](CANTOR_PALINDROME.md) |
| Odd-dimensional reduction and the six matrices in dimension three | [`reduction`](MathProblems/SymmetricUnitaryReduction/Basis.lean) · [`three_basis`](MathProblems/SymmetricUnitaryReduction/ThreeBasis.lean) | [Proof and extensions](SYMMETRIC_UNITARY_REDUCTION.md) |
| Symmetric unitary basis in dimension five | [`explicit_symmetric_unitary_orthogonal_basis_five`](MathProblems/SymmetricUnitaryFive/Main.lean) | [Verification report](FORMALIZATION_REPORT.md) |

## Reproduce

Use Elan, Git and Python 3.10 or later. The project pins Lean and Mathlib to 4.36.0. From the repository root in Bash 4 or later, run

```sh
cd lean
bash scripts/get_cache.sh
python3 -I -B scripts/generate_uniform_cantor_trace.py --check
python3 -I -B scripts/check_ternary_frontiers.py --check
python3 -I -B scripts/check_ternary_threshold_frontier.py --check
python3 -I -B scripts/check_optimal_finite.py
python3 -I -B scripts/check_ternary_optimality_independent.py
python3 -I -B scripts/check_doubled_graphs.py
lake build
python3 scripts/check_axioms.py
lake env lean Specification.lean
```

In Windows PowerShell, run the equivalent commands from the repository root.

```powershell
Set-Location lean
$imports = Get-ChildItem -Path MathProblems -Recurse -File -Filter '*.lean' |
  Get-Content -Encoding UTF8 |
  Where-Object { $_ -match '^import Mathlib[.]' } |
  ForEach-Object { ($_ -split ' ')[1] } | Sort-Object -Unique
lake exe cache get @imports
python -I -B scripts/generate_uniform_cantor_trace.py --check
python -I -B scripts/check_ternary_frontiers.py --check
python -I -B scripts/check_ternary_threshold_frontier.py --check
python -I -B scripts/check_optimal_finite.py
python -I -B scripts/check_ternary_optimality_independent.py
python -I -B scripts/check_doubled_graphs.py
lake build
python scripts/check_axioms.py
lake env lean Specification.lean
```

The [axiom audit](Audit.lean) checks **521 declarations** across the seven projects.
These include 140 for the odd-dimensional reduction, 89 for doubled graphs, 136 for ternary words (59 earlier and 77 for optimality), 53 for the uniform translation bound 145,
42 for parking functions, 29 for the bound 4 and 32 for the original dimension-five proof.
The [audit script](scripts/check_axioms.py) runs `lake env lean Audit.lean`
and permits only `propext`, `Classical.choice` and `Quot.sound`.

The [independent import test](Specification.lean) restates the targets using Mathlib objects.
For the reduction it checks seven statements, including the exact dimension-three family, using explicit finite sums and matrix entries.
For doubled graphs it uses modular cycle adjacency and explicit red and blue sums to check the canonical family and the D4 extension.
It checks the ternary square bounds using contiguous factors, positive periods and the signed root-length formula.
It also checks the parking-function classification using sorted preferences and finite functions,
both Cantor statements, the exact uniform shift and its optimality, the conditional arithmetic
implication, and the matrix theorems and basis.

The toolchain and full dependency revision list are locked in
`lean-toolchain` and `lake-manifest.json`. The cache is optional if all
dependencies are built from source. On a system with a read-only home,
set `XDG_CACHE_HOME` to a writable directory before fetching cache files.

## Long squares in ternary words

The [optimality proof](TERNARY_OPTIMALITY.md) retains the prescribed root-length
sequence from the [original result](TERNARY_SIX_PALINDROMES.md). All bounds
count the empty palindrome and exclude exponents equal to $9/4$. At threshold
10 the nonstrict coefficient 20 is attained. The strict real coefficients form
the interval $(20,\infty)$, so the smallest integer among them is 21.

| Starting length | Root length guarantee | Declaration |
| --- | --- | --- |
| 64 | Greater than $L/128$ | [`proportional_square_explicit`](MathProblems/TernarySixPalindromes/Main.lean) |
| 48 | Greater than $L/96$ | [`proportional_square_96`](MathProblems/TernarySixPalindromes/ImprovedBound.lean) |
| 19 | Greater than $L/33$ | [`proportional_square_33`](MathProblems/TernarySixPalindromes/NineBitBound.lean) |
| 10 | Greater than $L/21$ | [`optimal_parameters`](MathProblems/TernarySixPalindromes/Optimality.lean) |
| 10 | At least $L/20$ | [`prescribed_square_nonstrict_20_from_10`](MathProblems/TernarySixPalindromes/OptimalNonstrict.lean) |

```lean
import MathProblems
open TernarySixPalindromes

#check proportional_square_explicit
#check proportional_square_96
#check proportional_square_33
#check optimal_parameters
#check prescribed_square_nonstrict_20_from_10
#check guarantee_real_iff
#check arbitrary_guarantee_21_iff
#check fixed_scale_18_shifted
#check arbitrarily_late_fixed_scale
```

## Parking functions

For each positive length, [the classification](MathProblems/ParkingFunctions/Main.lean)
identifies every comparison word of maximum class size. The independent
[reference count](MathProblems/ParkingFunctions/SpecificationBridge.lean)
uses a nondecreasing rearrangement of the preferences and compares adjacent entries.

```lean
import MathProblems
open ParkingFunctions

#check maximizing_encoding_iff
#check odd_unique_maximum
#check even_maximizers
#check maximum_value
#check Reference.size_eq_classSize
```

The [proof guide](PARKING_FUNCTIONS.md) explains the injections, equality cases
and the distinction between the maximum-value identity and the subset recurrence.

## Cantor translations

### A single shift with bound 145

The [explicit shift](MathProblems/CantorUniformTranslation/Period.lean) works for every
Cantor point. The bound is attained on both rational and irrational inputs.
Its optimality concerns this fixed shift. The [proof guide](CANTOR_UNIFORM_TRANSLATION.md)
also explains the conditional implication for algebraic irrationals.

```lean
import MathProblems
open CantorUniformTranslation

#check exists_uniform_rational_translation
#check explicit_uniform_cap_145_all
#check rationalWitness_attains
#check exists_irrational_attainment
#check fixed_shift_cap_iff
#check fixed_shift_irrational_cap_iff
#check no_algebraic_irrational_cantor_of_unbounded_palindromes
```

### A point chosen for each shift, with bound 4

For every real shift there is a Cantor point whose translated canonical ternary
fractional expansion has no palindromic factor longer than 4. The point may
depend on the shift. A rational shift admits a rational witness. For a shift
of $3^{-13}$, every Cantor point produces a palindrome of length 4 or 5
within the first 13 digits, proving that 4 is optimal.

```lean
import MathProblems
open CantorPalindrome

#check universal_cap_four
#check rational_witness_cap_four
#check sharp_obstruction
#check universal_cap_iff
#check sharp_palindrome_cap
```

See the [paper](../preprints/integer-base-expansions/paper3-rational-translation-cantor-set.pdf), the [sharpness proof](MathProblems/CantorPalindrome/Sharpness.lean)
and the [formalization guide](CANTOR_PALINDROME.md).

## Odd-dimensional reduction

The [reduction guide](SYMMETRIC_UNITARY_REDUCTION.md) links the general theorems, the explicit three-dimensional basis and the comparison with the existing dimension-five proof. The [independent statements](Specification.lean) use the trace pairing linear in the first argument.

## Symmetric unitary basis in dimension five

The dimension-five project targets the explicit construction in §3 of
Qiyuan Ma's *Orthogonal bases of symmetric unitary matrices in odd
dimensions and the mixed-unitary rank of the symmetric Werner–Holevo
channel* (source revision `453e85733f2c6c95e6377f33e024f1fce0778d15`).
The general odd-dimensional conjecture, the interval certificates through dimension 67 and the mixed-unitary rank corollary remain outside this proof.

[Paper](../preprints/symmetric-unitaries/paper/paper.pdf) · [Construction](MathProblems/SymmetricUnitaryFive/Construction.lean) · [Main theorem](MathProblems/SymmetricUnitaryFive/Main.lean) · [Axiom checks](Audit.lean)

### Use the result

```lean
import MathProblems
open SymmetricUnitaryFive

#check explicit_symmetric_unitary_orthogonal_basis_five
#check exists_symmetric_unitary_orthogonal_basis_five
#check explicitBasisFive
#check explicitBasisFive_apply
```

The first theorem concerns the 15 matrices defined in `explicitMatrices`.
The second states existence without hypotheses. The last two declarations
give the basis and identify its entries with the explicit construction.

### Exact certificates

The coefficient computation uses two five-entry integer vectors, one for
the constant term and one for the coefficient of S. The three seeds and
their shifts are computed at scale 220. Python can regenerate the integer
numerator table, and Lean independently verifies all
375 entries against the formula using kernel computation. Symmetry,
unitarity, and the trace Gram identity are then checked at exact integer
scale and transported to the literal complex matrices. The proof uses
the Gram identities and a linear equivalence with upper-triangular
coordinates to establish dimension 15, independence, and span.

To regenerate the table separately, run

```sh
python3 scripts/generate_numerator_table.py
```

See [FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md) for verified results and timings.
