# A symmetric unitary basis in dimension five

The dimension-five project targets the explicit construction in §3 of
Qiyuan Ma's *Orthogonal bases of symmetric unitary matrices in odd
dimensions and the mixed-unitary rank of the symmetric Werner–Holevo
channel* (source revision `453e85733f2c6c95e6377f33e024f1fce0778d15`).
It does not formalize the general odd-dimensional conjecture, the
Krawczyk proofs through 67, or the mixed-unitary rank corollary.

[Paper](../preprints/symmetric-unitaries/paper/paper.pdf) · [Construction](MathProblems/SymmetricUnitaryFive/Construction.lean) · [Main theorem](MathProblems/SymmetricUnitaryFive/Main.lean) · [Axiom checks](Audit.lean)

## Use the result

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

## Reproduce

Use Elan, Git and Python 3.9 or later. The project pins Lean and Mathlib to 4.36.0. From the repository root in Bash 4 or later, run

```sh
cd lean
bash scripts/get_cache.sh
lake build
python3 scripts/check_axioms.py
lake env lean Specification.lean
```

In Windows PowerShell, run the equivalent commands from the repository root.

```powershell
Set-Location lean
$imports = Get-Content MathProblems/SymmetricUnitaryFive/*.lean |
  Where-Object { $_ -match '^import Mathlib[.]' } |
  ForEach-Object { ($_ -split ' ')[1] } | Sort-Object -Unique
lake exe cache get @imports
lake build
python scripts/check_axioms.py
lake env lean Specification.lean
```

The [separate import test](Specification.lean) restates the target independently of the construction and checks both the explicit and existential results against it.

The audit runs `lake env lean Audit.lean` and checks 32 declarations.
It allows only `propext`, `Classical.choice` and `Quot.sound`.

The toolchain and full dependency revision list are locked in
`lean-toolchain` and `lake-manifest.json`. The cache is optional if all
dependencies are built from source. On a system with a read-only home,
set `XDG_CACHE_HOME` to a writable directory before fetching cache files.

## Exact certificates

The coefficient computation uses two five-entry integer vectors, one for
the constant term and one for the coefficient of S. The three seeds and
their shifts are computed at scale 220. Python can regenerate the integer
numerator table, but is not part of the trusted proof: Lean verifies all
375 entries against the formula using kernel computation. Symmetry,
unitarity, and the trace Gram identity are then checked at exact integer
scale and transported to the literal complex matrices. The proof uses
the Gram identities and a linear equivalence with upper-triangular
coordinates to establish dimension 15, independence, and span.

To regenerate the table (not required for build):

```sh
python3 scripts/generate_numerator_table.py
```

See [FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md) for verified results and timings.
