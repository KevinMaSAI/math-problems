import MathProblems.SymmetricUnitaryReduction.Orthogonality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped BigOperators
namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

private noncomputable def tracePairing (B : Mat n) : Mat n →ₗ[ℂ] ℂ where
  toFun A := hs A B
  map_add' A D := by unfold hs; rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by unfold hs; rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply]

@[simp] private theorem tracePairing_apply (A B : Mat n) :
    tracePairing B A = hs A B := rfl

theorem linearIndependent_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Mat n)
    (hGram : ∀ i j, hs (M i) (M j) = if i = j then (n : ℂ) else 0) :
    LinearIndependent ℂ M := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h := congrArg (tracePairing (M j)) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, tracePairing_apply, hGram,
    smul_eq_mul, mul_ite, mul_zero, Fintype.sum_ite_eq'] at h
  exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem card_family (hn : Odd n) :
    Fintype.card (Fin (m n) × ZMod n) = n * (n + 1) / 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, m]
  rcases hn with ⟨k,hk⟩
  rw [hk]
  have h1 : (2*k+1+1)/2=k+1 := by omega
  rw [h1, show (2*k+1)*(2*k+1+1) = ((k+1)*(2*k+1))*2 by ring]
  exact (Nat.mul_div_cancel _ (by decide : 0 < 2)).symm

variable (hn : Odd n) (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (hμ : ∀ i, Admissible (μ i))
    (hE : ∀ i j, i < j → scalar (q n) (c i) (c j) (μ i) (μ j) = 0)

include hn hμ hE

theorem reduction_independent : LinearIndependent ℂ (family c μ) := by
  classical
  exact linearIndependent_of_gram _ (reduction_gram hn c μ hμ hE)

theorem reduction_span : Submodule.span ℂ (Set.range (family c μ)) = Sym n := by
  classical
  have hLe : Submodule.span ℂ (Set.range (family c μ)) ≤ Sym n := by
    apply Submodule.span_le.mpr
    rintro A ⟨p, rfl⟩
    exact (mem_sym_iff_transpose _).2 (mat_transpose _ _ _ (hμ p.1))
  have hRank := (finrank_span_eq_card (reduction_independent hn c μ hμ hE)).trans
    (card_family hn)
  apply Submodule.eq_of_le_of_finrank_le hLe
  rw [hRank, finrank_sym]

noncomputable def reduction_basis : Module.Basis (Fin (m n) × ZMod n) ℂ (Sym n) :=
  (Module.Basis.span (reduction_independent hn c μ hμ hE)).map
    (LinearEquiv.ofEq _ _ (reduction_span hn c μ hμ hE))

@[simp] theorem reduction_basis_apply (p : Fin (m n) × ZMod n) :
    (reduction_basis hn c μ hμ hE p : Mat n) = family c μ p := by
  simp [reduction_basis]

/-- A uniform reduction for any odd modulus, with no primality assumption. -/
theorem reduction :
    (∀ p, (family c μ p).transpose = family c μ p) ∧
    (∀ p, family c μ p * (family c μ p).conjTranspose = 1) ∧
    (∀ p, (family c μ p).conjTranspose * family c μ p = 1) ∧
    (∀ p z, hs (family c μ p) (family c μ z) = if p = z then (n : ℂ) else 0) ∧
    LinearIndependent ℂ (family c μ) ∧
    Submodule.span ℂ (Set.range (family c μ)) = Sym n ∧
    (∃ B : Module.Basis (Fin (m n) × ZMod n) ℂ (Sym n),
      ∀ p, (B p : Mat n) = family c μ p) :=
  ⟨fun p => mat_transpose _ _ _ (hμ p.1),
   fun p => mat_mul_conjTranspose _ _ _ (hμ p.1),
   fun p => mat_conjTranspose_mul _ _ _ (hμ p.1),
   reduction_gram hn c μ hμ hE, reduction_independent hn c μ hμ hE,
   reduction_span hn c μ hμ hE,
   ⟨reduction_basis hn c μ hμ hE, reduction_basis_apply hn c μ hμ hE⟩⟩

end SymmetricUnitaryReduction
