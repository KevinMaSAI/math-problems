import MathProblems.DoubledGraphs.CycleChord
import MathProblems.DoubledGraphs.ComplementLift
import Mathlib.Tactic.FinCases

namespace DoubledGraphs

/-- Keep the old labels and append the four fresh labels in path order. -/
def familyLiftEquiv (k : ℕ) :
    (Fin (2*k+1) ⊕ Fin 4) ≃ Fin (2*(k+2)+1) where
  toFun
    | .inl x => ⟨x.val, by have := x.isLt; omega⟩
    | .inr i => ⟨2*k+1+i.val, by have := i.isLt; omega⟩
  invFun x := if h : x.val < 2*k+1 then
    .inl ⟨x.val, h⟩
  else
    .inr ⟨x.val - (2*k+1), by have := x.isLt; omega⟩
  left_inv := by
    intro z
    cases z with
    | inl x =>
      change (if h : x.val < 2*k+1 then Sum.inl (⟨x.val, h⟩ : Fin (2*k+1))
        else Sum.inr (⟨x.val - (2*k+1), by have := x.isLt; omega⟩ : Fin 4)) = _
      rw [dite_eq_left x.isLt]
    | inr i =>
      change (if h : 2*k+1+i.val < 2*k+1 then
        Sum.inl (⟨2*k+1+i.val, h⟩ : Fin (2*k+1)) else
        Sum.inr (⟨2*k+1+i.val - (2*k+1), by have := i.isLt; omega⟩ : Fin 4)) = _
      rw [dite_eq_right (by omega)]
      apply congrArg Sum.inr
      apply Fin.ext
      simp
  right_inv := by
    intro x
    have hx := x.isLt
    dsimp only
    by_cases h : x.val < 2*k+1
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      apply Fin.ext
      change 2*k+1+(x.val-(2*k+1)) = x.val
      omega

@[simp] theorem familyLiftEquiv_inl_val (k : ℕ) (x : Fin (2*k+1)) :
    (familyLiftEquiv k (.inl x)).val = x.val := rfl

@[simp] theorem familyLiftEquiv_inr_val (k : ℕ) (i : Fin 4) :
    (familyLiftEquiv k (.inr i)).val = 2*k+1+i.val := rfl

/-- The four-vertex lift at the closing edge is exactly the same labeled graph
on the cycle that has four more vertices, up to the label-append bijection. -/
def familyLiftIso {k : ℕ} (hk : 2 ≤ k) :
    liftGraph (familyGraph k) (closingLast k) 0 ≃g familyGraph (k+2) where
  toEquiv := familyLiftEquiv k
  map_rel_iff' := by
    intro x y
    rcases x with x | i <;> rcases y with y | j
    · have hx := x.isLt
      have hy := y.isLt
      simp only [liftGraph_adj_old, familyGraph_adj, cycleChordAdj, link,
        ne_eq, Fin.ext_iff, familyLiftEquiv_inl_val, closingLast_val, label_zero_val]
      omega
    · have hx := x.isLt
      fin_cases j <;>
        simp only [liftGraph_adj_old_new, liftCross, familyGraph_adj, cycleChordAdj,
          ne_eq, Fin.ext_iff, familyLiftEquiv_inl_val, familyLiftEquiv_inr_val,
          closingLast_val, label_zero_val] <;> omega
    · have hy := y.isLt
      fin_cases i <;>
        simp only [liftGraph_adj_new_old, liftCross, familyGraph_adj, cycleChordAdj,
          ne_eq, Fin.ext_iff, familyLiftEquiv_inl_val, familyLiftEquiv_inr_val,
          closingLast_val, label_zero_val] <;> omega
    · fin_cases i <;> fin_cases j <;>
        simp [liftGraph_adj_new, liftFresh, link, familyGraph_adj, cycleChordAdj,
          Fin.ext_iff] <;> omega

@[simp] theorem familyLiftIso_zero {k : ℕ} (hk : 2 ≤ k) :
    familyLiftIso hk (.inl 0) = 0 := by
  apply Fin.ext
  simp [familyLiftIso]

@[simp] theorem familyLiftIso_last {k : ℕ} (hk : 2 ≤ k) :
    familyLiftIso hk (.inr (3 : Fin 4)) = closingLast (k+2) := by
  apply Fin.ext
  change 2*k+1+3 = 2*(k+2)
  omega

end DoubledGraphs
