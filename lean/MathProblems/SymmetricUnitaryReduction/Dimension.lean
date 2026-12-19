import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace SymmetricUnitaryReduction

open scoped BigOperators

/-- The complex submodule of symmetric square matrices on a given index type. -/
def symmetricSubmodule (ι : Type*) : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {A | ∀ i j, A i j = A j i}
  zero_mem' := by intro i j; rfl
  add_mem' := by
    intro A B ha hb i j
    change A i j + B i j = A j i + B j i
    rw [ha i j, hb i j]
  smul_mem' := by
    intro c A ha i j
    change c * A i j = c * A j i
    rw [ha i j]

/-- The complex symmetric matrices, indexed by the residue classes modulo n. -/
def Sym (n : ℕ) : Submodule ℂ (Matrix (ZMod n) (ZMod n) ℂ) :=
  symmetricSubmodule (ZMod n)

theorem mem_sym_iff {n : ℕ} (A : Matrix (ZMod n) (ZMod n) ℂ) :
    A ∈ Sym n ↔ ∀ i j, A i j = A j i := Iff.rfl

theorem mem_sym_iff_transpose {n : ℕ} (A : Matrix (ZMod n) (ZMod n) ℂ) :
    A ∈ Sym n ↔ A.transpose = A := by
  constructor
  · intro h
    ext i j
    exact (mem_sym_iff A).mp h j i
  · intro h
    apply (mem_sym_iff A).mpr
    intro i j
    exact congrFun (congrFun h j) i

/-- An upper-triangular entry, indexed by its column and a row up to that column. -/
abbrev UpperEntry (n : ℕ) := Σ j : Fin n, Fin (j.val + 1)

def upperRow {n : ℕ} (a : UpperEntry n) : Fin n :=
  ⟨a.2.val, by have := a.2.isLt; have := a.1.isLt; omega⟩

def sortedEntry {n : ℕ} (i j : Fin n) : UpperEntry n :=
  if h : i.val ≤ j.val then ⟨j, ⟨i.val, by omega⟩⟩
  else ⟨i, ⟨j.val, by omega⟩⟩

theorem sortedEntry_swap {n : ℕ} (i j : Fin n) :
    sortedEntry i j = sortedEntry j i := by
  by_cases h : i.val ≤ j.val
  · by_cases h' : j.val ≤ i.val
    · have he : i = j := Fin.ext (Nat.le_antisymm h h')
      rw [he]
    · simp [sortedEntry, h, h']
  · have h' : j.val ≤ i.val := by omega
    simp [sortedEntry, h, h']

@[simp] theorem sortedEntry_upperRow {n : ℕ} (a : UpperEntry n) :
    sortedEntry (upperRow a) a.1 = a := by
  have h : (upperRow a).val ≤ a.1.val := by
    change a.2.val ≤ a.1.val
    have := a.2.isLt
    omega
  rw [sortedEntry, dite_eq_left h]
  cases a
  rfl

/-- Independent upper-triangular entries parameterize all symmetric matrices. -/
def symmetricCoordinates {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    symmetricSubmodule ι ≃ₗ[ℂ] (UpperEntry n → ℂ) where
  toFun A a := A.val (e.symm (upperRow a)) (e.symm a.1)
  invFun f := ⟨Matrix.of (fun i j ↦ f (sortedEntry (e i) (e j))),
    fun i j ↦ congrArg f (sortedEntry_swap (e i) (e j))⟩
  left_inv A := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change A.val (e.symm (upperRow (sortedEntry (e i) (e j))))
      (e.symm (sortedEntry (e i) (e j)).1) = A.val i j
    by_cases h : (e i).val ≤ (e j).val
    · rw [sortedEntry, dite_eq_left h]
      change A.val (e.symm (e i)) (e.symm (e j)) = A.val i j
      rw [e.symm_apply_apply, e.symm_apply_apply]
    · rw [sortedEntry, dite_eq_right h]
      change A.val (e.symm (e j)) (e.symm (e i)) = A.val i j
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact A.property j i
  right_inv f := by
    funext a
    change f (sortedEntry (e (e.symm (upperRow a))) (e (e.symm a.1))) = f a
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem upperEntry_card (n : ℕ) :
    Fintype.card (UpperEntry n) = n * (n + 1) / 2 := by
  have hsum (m : ℕ) : 2 * (∑ j : Fin m, (j.val + 1)) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.mul_add, ih]
      ring
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := hsum n
  omega

theorem finrank_sym (n : ℕ) [NeZero n] :
    Module.finrank ℂ (Sym n) = n * (n + 1) / 2 := by
  classical
  let e : ZMod n ≃ Fin n := (ZMod.finEquiv n).toEquiv.symm
  change Module.finrank ℂ (symmetricSubmodule (ZMod n)) = _
  exact (symmetricCoordinates e).finrank_eq.trans ((Module.finrank_pi ℂ).trans (upperEntry_card n))

end SymmetricUnitaryReduction
