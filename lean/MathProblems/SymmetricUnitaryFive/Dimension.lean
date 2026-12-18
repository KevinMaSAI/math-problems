import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

namespace SymmetricUnitaryFive

open scoped BigOperators

/-- The complex subspace consisting of the symmetric five-by-five matrices. -/
def symmetricSubmoduleFive : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ) where
  carrier := {A | A.transpose = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro A B hA hB
    change A.transpose = A at hA
    change B.transpose = B at hB
    change (A + B).transpose = A + B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' := by
    intro c A hA
    change A.transpose = A at hA
    change (c • A).transpose = c • A
    rw [Matrix.transpose_smul, hA]

@[simp] theorem mem_symmetricSubmoduleFive (A : Matrix (Fin 5) (Fin 5) ℂ) :
    A ∈ symmetricSubmoduleFive ↔ A.transpose = A := Iff.rfl

private abbrev UpperFive := {p : Fin 5 × Fin 5 // p.1 ≤ p.2}

private theorem card_upperFive : Fintype.card UpperFive = 15 := by decide

/-- A symmetric matrix is determined by the entries on and above its diagonal. -/
private def upperCoordinates : symmetricSubmoduleFive →ₗ[ℂ] (UpperFive → ℂ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem upperCoordinates_injective : Function.Injective upperCoordinates := by
  intro A B h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  by_cases hij : i ≤ j
  · exact congrFun h ⟨(i, j), hij⟩
  · have hji : j ≤ i := le_of_not_ge hij
    have hA : A.val j i = A.val i j :=
      congrArg (fun X : Matrix (Fin 5) (Fin 5) ℂ => X i j) A.property
    have hB : B.val j i = B.val i j :=
      congrArg (fun X : Matrix (Fin 5) (Fin 5) ℂ => X i j) B.property
    exact hA.symm.trans ((congrFun h ⟨(j, i), hji⟩).trans hB)

private theorem upperCoordinates_surjective : Function.Surjective upperCoordinates := by
  intro f
  let A : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
    if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  have hA : A.transpose = A := by
    apply Matrix.ext
    intro i j
    change A j i = A i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [A, hij.le, not_le_of_gt hij]
    · subst j
      rfl
    · simp [A, hij.le, not_le_of_gt hij]
  refine ⟨⟨A, hA⟩, ?_⟩
  funext p
  change A p.val.1 p.val.2 = f p
  simp [A, p.property]

/-- The space of symmetric five-by-five complex matrices has dimension fifteen. -/
theorem finrank_symmetricSubmoduleFive :
    Module.finrank ℂ symmetricSubmoduleFive = 15 := by
  let e : symmetricSubmoduleFive ≃ₗ[ℂ] (UpperFive → ℂ) :=
    LinearEquiv.ofBijective upperCoordinates
      ⟨upperCoordinates_injective, upperCoordinates_surjective⟩
  exact e.finrank_eq.trans ((Module.finrank_pi ℂ).trans card_upperFive)

/-- Hilbert–Schmidt pairing against a fixed second argument, bundled as a complex linear map. -/
private noncomputable def tracePairing (B : Matrix (Fin 5) (Fin 5) ℂ) :
    Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℂ] ℂ where
  toFun A := Matrix.trace (A * B.conjTranspose)
  map_add' A D := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

@[simp] private theorem tracePairing_apply
    (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    tracePairing B A = Matrix.trace (A * B.conjTranspose) := rfl

/-- The diagonal Gram identities imply complex linear independence. -/
theorem linearIndependent_of_trace_gram_five
    (M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ)
    (hGram : ∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) : LinearIndependent ℂ M := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := congrArg (tracePairing (M j)) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, tracePairing_apply, hGram,
    smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq'] at h
  exact (mul_eq_zero.mp h).resolve_right (by norm_num)

/-- An independent family of fifteen symmetric matrices spans the full symmetric space. -/
theorem span_eq_symmetricSubmoduleFive
    (M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ)
    (hSymm : ∀ i, (M i).transpose = M i)
    (hInd : LinearIndependent ℂ M) :
    Submodule.span ℂ (Set.range M) = symmetricSubmoduleFive := by
  have hLe : Submodule.span ℂ (Set.range M) ≤ symmetricSubmoduleFive := by
    apply Submodule.span_le.mpr
    rintro A ⟨i, rfl⟩
    exact hSymm i
  have hRank : Module.finrank ℂ (Submodule.span ℂ (Set.range M)) = 15 :=
    (finrank_span_eq_card hInd).trans (Fintype.card_fin 15)
  apply Submodule.eq_of_le_of_finrank_le hLe
  rw [hRank]
  exact finrank_symmetricSubmoduleFive.le

/-- A symmetric family with the given Gram matrix is independent and spans the symmetric space. -/
theorem linearIndependent_and_span
    (M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ)
    (hSymm : ∀ i, (M i).transpose = M i)
    (hGram : ∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) :
    LinearIndependent ℂ M ∧
      ∀ A : Matrix (Fin 5) (Fin 5) ℂ,
        A ∈ Submodule.span ℂ (Set.range M) ↔ A.transpose = A := by
  have hInd := linearIndependent_of_trace_gram_five M hGram
  refine ⟨hInd, fun A => ?_⟩
  rw [span_eq_symmetricSubmoduleFive M hSymm hInd]
  exact mem_symmetricSubmoduleFive A

/-- The same family as an indexed basis of the symmetric-matrix submodule. -/
noncomputable def basisOfTraceGramFive
    (M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ)
    (hSymm : ∀ i, (M i).transpose = M i)
    (hGram : ∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) :
    Module.Basis (Fin 15) ℂ symmetricSubmoduleFive :=
  let hInd := linearIndependent_of_trace_gram_five M hGram
  (Module.Basis.span hInd).map (LinearEquiv.ofEq _ _ (span_eq_symmetricSubmoduleFive M hSymm hInd))

@[simp] theorem basisOfTraceGramFive_apply
    (M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ)
    (hSymm : ∀ i, (M i).transpose = M i)
    (hGram : ∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) (i : Fin 15) :
    (basisOfTraceGramFive M hSymm hGram i : Matrix (Fin 5) (Fin 5) ℂ) = M i := by
  simp [basisOfTraceGramFive]

end SymmetricUnitaryFive
