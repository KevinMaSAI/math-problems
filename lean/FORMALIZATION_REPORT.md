# Formalization report: an explicit dimension-five basis

## Scope and revision

- Manuscript: Qiyuan Ma, *Orthogonal bases of symmetric unitary matrices in odd dimensions and the mixed-unitary rank of the symmetric Werner–Holevo channel*, explicit dimension-five construction, Theorem `thm:n5`.
- Source revision: `453e85733f2c6c95e6377f33e024f1fce0778d15`.
- Lean: `4.36.0`, Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Windows and Linux x86_64.
- Mathlib: `v4.36.0`, full revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The exact transitive pins are in `lake-manifest.json`.
- Not formalized: the general odd-dimensional conjecture, the Krawczyk/Arb certification through dimension 67, and the mixed-unitary-rank corollary.

## Exported results

Import `MathProblems`. The main theorem in namespace `SymmetricUnitaryFive` is:

```lean
theorem exists_symmetric_unitary_orthogonal_basis_five :
    ∃ M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ,
      (∀ i, (M i).transpose = M i) ∧
      (∀ i, M i * (M i).conjTranspose = 1) ∧
      (∀ i, (M i).conjTranspose * M i = 1) ∧
      (∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
        if i = j then (5 : ℂ) else 0) ∧
      LinearIndependent ℂ M ∧
      (∀ A : Matrix (Fin 5) (Fin 5) ℂ, A ∈ Submodule.span ℂ (Set.range M) ↔
        A.transpose = A)
```

`explicit_symmetric_unitary_orthogonal_basis_five` establishes the same
five properties for the named family `explicitMatrices`, without
an existential wrapper. `explicitBasisFive` has type
`Module.Basis (Fin 15) ℂ symmetricSubmoduleFive`.
`explicitBasisFive_apply` identifies each of its matrices with the
corresponding explicit matrix.

## Proof architecture

| Module | Checked role |
| --- | --- |
| `Parameters.lean` | Defines `omega` by the literal complex exponential and `S` by the specified real square root. Proves the fifth-root, cyclotomic, quadratic and conjugation relations. |
| `ExactArithmetic.lean` | Represents a cleared-denominator coefficient as two cyclic integer vectors. Proves soundness of addition, multiplication, conjugation and zero tests under complex evaluation. In particular, a constant vector evaluates to zero by the cyclotomic relation. |
| `Construction.lean` | Defines the three seeds and 15 shifts directly in ℂ. Gives exact scaled numerator formulas, an indexing bijection with `Fin 3 × Fin 5`, and the complex scaling relation. |
| `Agreement.lean` | Proves that cyclic subtraction agrees with subtraction in `ZMod 5` and that the permuted spectrum for the third seed yields the manuscript's `k(3d)`. |
| `NumeratorTable.lean` | Caches 375 integer coefficient pairs. The Lean kernel checks all table entries against the numerator formula; the optional Python generator is not part of the proof. |
| `Certificates.lean` | Kernel-checks 375 symmetry entries, 375 row-unitarity entries and 225 ordered Gram entries using the cached exact coefficients. |
| `Verification.lean` | Transports the exact computations to actual complex matrices by evaluation and cancellation of 220 or 48400. The reverse unitary identity follows from direct finiteness of square matrices. |
| `Dimension.lean` | Takes the trace pairing of a linear relation with each basis candidate to prove independence. Restricting to upper-triangular entries is a linear equivalence with a 15-coordinate space, proving dimension and span equality. |
| `Main.lean` | Exports the explicit and existential theorems and packages the mathematical basis. |

## Local verification on Windows

The timings below describe the original 32-declaration matrix audit.
The [current project audit](README.md#reproduce) covers 521 declarations across seven developments. The [general reduction](SYMMETRIC_UNITARY_REDUCTION.md) now includes an entrywise comparison with this construction.

The Lean sources were prepared with OpenAI Dot. A separate Windows checkout
recompiled all project modules from source with Lean 4.36.0. It used
Mathlib's upstream binary cache for dependencies only. All nine dependency
revisions matched the manifest. The local checks used the original Lean
files from the submitted archive, with no changes to their contents.

| Check | Result | Elapsed time |
| --- | --- | --- |
| `lake build` | Passed | 254.56 s |
| `python scripts/check_axioms.py` | Passed for 32 declarations | 21.85 s |
| Separate import of `MathProblems` with the specification restated | Passed | 16.16 s |

Timings exclude dependency installation. The build emitted module import and unused tactic warnings. The [separate import](Specification.lean) checked
both the explicit theorem and the unconditional existence theorem
against the statement above. It also checked the type of the basis and
the identity of its entries with the given matrices.

The [audit](Audit.lean) reported exactly `propext`, `Classical.choice`
and `Quot.sound` for each main theorem. The audit script checks the
allowed dependencies and requires both main theorems and both basis
declarations to appear in the audit.

### Comparison with the manuscript

Both [original verifiers](../preprints/symmetric-unitaries/code/) passed.
The rational-arithmetic implementation independently reproduced each
of the 375 entries in [the Lean table](MathProblems/SymmetricUnitaryFive/NumeratorTable.lean).
Multiplying each entry by 220 gave the same ten integer coefficients,
including the two five-term components, in all 375 cases.

Within Lean, `cachedNumerator_eq` proves the table agrees with the defining
formula. The [certificates](MathProblems/SymmetricUnitaryFive/Certificates.lean)
use `decide +kernel`. The proof of the complex identities uses the
[evaluation lemmas](MathProblems/SymmetricUnitaryFive/Verification.lean).
The Python comparisons add a check against transcription errors.

## Reproduction

See the [local commands](README.md) and the
[GitHub Actions workflow](../.github/workflows/lean.yml).
The original Linux run reported a separate build in 133.029 seconds
and a 32-declaration audit in 3.110 seconds. The Windows timings above
come from the independent local build.
