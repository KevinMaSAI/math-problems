import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace SymmetricUnitaryReduction

/-- Complex-valued functions invariant under the index involution (x ↦ -x). -/
def evenFunctions (n : ℕ) : Submodule ℂ (ZMod n → ℂ) where
  carrier := {f | ∀ x, f (-x) = f x}
  zero_mem' := by intro x; rfl
  add_mem' := by
    intro f g hf hg x
    change f (-x) + g (-x) = f x + g x
    rw [hf x, hg x]
  smul_mem' := by
    intro c f hf x
    change c * f (-x) = c * f x
    rw [hf x]

@[simp] theorem mem_evenFunctions {n : ℕ} (f : ZMod n → ℂ) :
    f ∈ evenFunctions n ↔ ∀ x, f (-x) = f x := Iff.rfl

section Coordinates

variable {n : ℕ} [NeZero n]

private def rep (x : ZMod n) : Fin (n / 2 + 1) :=
  ⟨min x.val (-x).val, by
    by_cases h : x = 0
    · simp [h]
    · let : NeZero x := ⟨h⟩
      have hn := ZMod.val_neg_of_ne_zero x
      have hx := x.val_lt
      rw [hn]
      omega⟩

private theorem rep_neg (x : ZMod n) : rep (-x) = rep x := by
  apply Fin.ext
  change min (-x).val (-(-x)).val = min x.val (-x).val
  rw [neg_neg, min_comm]

private theorem cast_rep (x : ZMod n) :
    ((rep x).val : ZMod n) = x ∨ ((rep x).val : ZMod n) = -x := by
  change ((min x.val (-x).val : ℕ) : ZMod n) = x ∨
    ((min x.val (-x).val : ℕ) : ZMod n) = -x
  rcases le_total x.val (-x).val with h | h
  · rw [min_eq_left h, ZMod.natCast_zmod_val]
    exact Or.inl rfl
  · rw [min_eq_right h, ZMod.natCast_zmod_val]
    exact Or.inr rfl

private theorem rep_cast (i : Fin (n / 2 + 1)) : rep (i.val : ZMod n) = i := by
  apply Fin.ext
  change min ((i.val : ℕ) : ZMod n).val (-((i.val : ℕ) : ZMod n)).val = i.val
  have hi := i.isLt
  have hn := NeZero.pos n
  have hv := ZMod.val_natCast_of_lt (a := i.val) (n := n) (by omega)
  rw [hv]
  by_cases h : (i.val : ZMod n) = 0
  · have hzero : i.val = 0 := by rw [← hv, h, ZMod.val_zero]
    simp [hzero]
  · let : NeZero (i.val : ZMod n) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero, hv]
    exact min_eq_left (by omega)

/-- Choose one coordinate from each negation orbit, including the fixed points. -/
def evenCoordinates : evenFunctions n ≃ₗ[ℂ] (Fin (n/2 + 1) → ℂ) where
  toFun f i := f.val (i.val : ZMod n)
  invFun g := ⟨fun x => g (rep x), fun x => congrArg g (rep_neg x)⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    change f.val (((rep x).val : ℕ) : ZMod n) = f.val x
    rcases cast_rep x with hx | hx
    · rw [hx]
    · rw [hx]
      exact f.property x
  right_inv := by
    intro g
    funext i
    exact congrArg g (rep_cast i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension formula holds even when the cyclic group has even order. -/
theorem finrank_evenFunctions :
    Module.finrank ℂ (evenFunctions n) = n/2 + 1 :=
  (evenCoordinates (n := n)).finrank_eq.trans
    ((Module.finrank_pi ℂ).trans (Fintype.card_fin _))

theorem finrank_evenFunctions_odd (hn : Odd n) :
    Module.finrank ℂ (evenFunctions n) = (n+1)/2 := by
  obtain ⟨a, ha⟩ := hn
  rw [finrank_evenFunctions]
  omega

end Coordinates

section Gram

variable {n : ℕ} [NeZero n]

/-- The unweighted coordinate pairing, linear in the first argument. -/
def evenPairing (a b : evenFunctions n) : ℂ :=
  ∑ x, a.val x * conj (b.val x)

private def pairAgainst (b : evenFunctions n) : evenFunctions n →ₗ[ℂ] ℂ where
  toFun a := evenPairing a b
  map_add' a c := by
    change (∑ x, (a.val x + c.val x) * conj (b.val x)) =
      (∑ x, a.val x * conj (b.val x)) + (∑ x, c.val x * conj (b.val x))
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    change (∑ x, (r * a.val x) * conj (b.val x)) =
      r * (∑ x, a.val x * conj (b.val x))
    simp only [mul_assoc, Finset.mul_sum]

@[simp] private theorem pairAgainst_apply (a b : evenFunctions n) :
    pairAgainst b a = evenPairing a b := rfl

private theorem li_evenGram {m : ℕ} (f : Fin m → evenFunctions n) (z : ℂ)
    (hz : z ≠ 0) (hg : ∀ i j, evenPairing (f i) (f j) = if i = j then z else 0) :
      LinearIndependent ℂ f := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hj := congrArg (pairAgainst (f j)) hc
  rw [map_sum, map_zero] at hj
  simp only [map_smul, pairAgainst_apply, hg, smul_eq_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq'] at hj
  exact (mul_eq_zero.mp hj).resolve_right hz

/-- A full finite family with nonzero constant Gram diagonal gives a basis. -/
noncomputable def basisEvenOfGram {m : ℕ} (f : Fin m → evenFunctions n)
    (hm : Module.finrank ℂ (evenFunctions n) = m) (z : ℂ) (hz : z ≠ 0)
    (hg : ∀ i j, evenPairing (f i) (f j) = if i = j then z else 0) :
      Module.Basis (Fin m) ℂ (evenFunctions n) := by
  classical
  have hi := li_evenGram f z hz hg
  have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) =
      Module.finrank ℂ (evenFunctions n) :=
    (finrank_span_eq_card hi).trans ((Fintype.card_fin _).trans hm.symm)
  exact Module.Basis.mk hi (Submodule.eq_top_of_finrank_eq hd).ge

@[simp] theorem basisEvenOfGram_apply {m : ℕ} (f : Fin m → evenFunctions n)
    (hm : Module.finrank ℂ (evenFunctions n) = m) (z : ℂ) (hz : z ≠ 0)
    (hg : ∀ i j, evenPairing (f i) (f j) = if i = j then z else 0) (i : Fin m) :
    basisEvenOfGram f hm z hz hg i = f i := by
  unfold basisEvenOfGram
  exact Module.Basis.mk_apply _ _ i

private def zeroImpulse : evenFunctions n := ⟨fun x => if x = 0 then 1 else 0, by
  intro x
  simp only [neg_eq_zero]⟩

private def evenEval (x : ZMod n) : evenFunctions n →ₗ[ℂ] ℂ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero n] in
@[simp] private theorem evenEval_apply (x : ZMod n) (f : evenFunctions n) :
    evenEval x f = f.val x := rfl

/-- A full family with constant Gram diagonal (n) and all zero-coordinate
moduli equal to one would force its cardinality to be (n). -/
theorem evenGram_unit_zero_card {m : ℕ} (f : Fin m → evenFunctions n)
    (hm : Module.finrank ℂ (evenFunctions n) = m)
    (hf : ∀ i, ‖(f i).val 0‖ = 1)
    (hg : ∀ i j, evenPairing (f i) (f j) = if i = j then (n : ℂ) else 0) :
    m = n := by
  classical
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  let b := basisEvenOfGram f hm (n : ℂ) hn hg
  have hb (i : Fin m) : b i = f i := basisEvenOfGram_apply _ _ _ _ _ _
  have hsum : ∑ i, b.repr zeroImpulse i • f i = zeroImpulse := by
    simpa only [hb] using b.sum_repr zeroImpulse
  have hcoord (j : Fin m) : b.repr zeroImpulse j * (n : ℂ) = conj ((f j).val 0) := by
    have hp := congrArg (pairAgainst (f j)) hsum
    rw [map_sum] at hp
    simp only [map_smul, pairAgainst_apply, hg, smul_eq_mul, mul_ite, mul_zero,
      Fintype.sum_ite_eq'] at hp
    rw [hp]
    simp only [evenPairing, zeroImpulse, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  have hv := congrArg (evenEval (0 : ZMod n)) hsum
  rw [map_sum] at hv
  simp only [map_smul, evenEval_apply, smul_eq_mul] at hv
  change (∑ i, b.repr zeroImpulse i * (f i).val 0) = _ at hv
  have hv' := congrArg (fun z : ℂ => z * (n : ℂ)) hv
  rw [Finset.sum_mul] at hv'
  have hzterm (j : Fin m) : b.repr zeroImpulse j * (f j).val 0 * (n : ℂ) = 1 := by
    rw [show b.repr zeroImpulse j * (f j).val 0 * (n : ℂ) =
      (b.repr zeroImpulse j * (n : ℂ)) * (f j).val 0 by ring, hcoord,
      Complex.conj_mul', hf j]
    simp
  have hsum1 : (∑ i, b.repr zeroImpulse i * (f i).val 0 * (n : ℂ)) = (m : ℂ) := by
    calc
      _ = ∑ _ : Fin m, (1 : ℂ) := Finset.sum_congr rfl (fun i _ => hzterm i)
      _ = _ := by simp
  have hd : (zeroImpulse (n := n)).val 0 = 1 := by simp [zeroImpulse]
  rw [hsum1, hd, one_mul] at hv'
  exact_mod_cast hv'

end Gram

end SymmetricUnitaryReduction
