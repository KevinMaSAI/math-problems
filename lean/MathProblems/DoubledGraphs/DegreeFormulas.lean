import MathProblems.DoubledGraphs.ComplementLift

/-! Explicit degree calculations by decomposition into old and fresh vertices. -/

namespace DoubledGraphs

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable (C : Coloring G) (u v : V)

private theorem sum_cross_weight : (∑ i : Fin 4, liftCrossWeight i) = 4 := by decide

@[simp] theorem liftBlue_red_old (x : V) :
    (liftBlue C u v).red (.inl x) = C.red x + 4 := by
  simp only [Coloring.red, Fintype.sum_sum_type, liftBlue_weight_old_old,
    liftBlue_weight_old_new, sum_cross_weight]

/-- Explicit red degree at each fresh vertex, indexed in path order. -/
def freshRed (n : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then 1 else if i = 1 then 2*n+2 else if i = 2 then 2*n+1 else 2

/-- Explicit blue degree at each fresh vertex, indexed in path order. -/
def freshBlue (n : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then 2*n+1 else if i = 1 then 0 else if i = 2 then 1 else 2*n

private theorem sum_fresh_red (i : Fin 4) :
    (∑ j : Fin 4, liftFreshWeight i j) =
      (if i = 0 ∨ i = 2 then 1 else 2) :=
  (show ∀ i : Fin 4, (∑ j : Fin 4, liftFreshWeight i j) =
      (if i = 0 ∨ i = 2 then 1 else 2) by decide) i

theorem liftBlue_red_new (i : Fin 4) :
    (liftBlue C u v).red (.inr i) = freshRed (Fintype.card V) i := by
  simp only [Coloring.red, Fintype.sum_sum_type, liftBlue_weight_new_old,
    liftBlue_weight_new_new, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, sum_fresh_red]
  fin_cases i <;> norm_num [freshRed, liftCrossWeight] <;> omega

variable [DecidableRel G.Adj]

private def crossBlue (x : V) (i : Fin 4) : ℕ :=
  if liftCross u v x i then 2 - liftCrossWeight i else 0

private def innerBlue (i j : Fin 4) : ℕ :=
  if liftFresh i j then 2 - liftFreshWeight i j else 0

private theorem sum_cross_blue (hne : u ≠ v) (x : V) :
    (∑ i : Fin 4, crossBlue u v x i) = if x = u ∨ x = v then 2 else 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  by_cases hu : x = u
  · subst x
    norm_num [crossBlue, liftCross, liftCrossWeight, hne]
  · by_cases hv : x = v
    · subst x
      norm_num [crossBlue, liftCross, liftCrossWeight, hne.symm]
    · norm_num [crossBlue, liftCross, liftCrossWeight, hu, hv]

private theorem sum_inner_blue (i : Fin 4) :
    (∑ j : Fin 4, innerBlue i j) = (if i = 0 then 3 else if i = 1 then 0
      else if i = 2 then 1 else 2) :=
  (show ∀ i : Fin 4, (∑ j : Fin 4, innerBlue i j) =
    (if i = 0 then 3 else if i = 1 then 0 else if i = 2 then 1 else 2) by decide) i

private theorem sum_missing_one (x : V) :
    (∑ w : V, if w = x then (0 : ℕ) else 2) + 2 = 2 * Fintype.card V := by
  have h : (∑ w : V, if w = x then (2 : ℕ) else 0) = 2 := by simp
  have heq : ∀ w : V, (if w = x then (0 : ℕ) else 2) +
      (if w = x then 2 else 0) = 2 := fun w => by split <;> simp_all
  calc
    _ = (∑ w : V, if w = x then (0 : ℕ) else 2) +
        (∑ w : V, if w = x then (2 : ℕ) else 0) := by simp only [h]
    _ = ∑ w : V, ((if w = x then (0 : ℕ) else 2) +
        (if w = x then 2 else 0)) := Finset.sum_add_distrib.symm
    _ = _ := by simp [heq, Nat.mul_comm]

private theorem sum_old_blue_new (i : Fin 4) :
    (∑ w : V, crossBlue u v w i) =
      if i = 0 ∨ i = 3 then 2 * Fintype.card V - 2 else 0 := by
  fin_cases i
  · have h := sum_missing_one u
    have heq : ∀ w, crossBlue u v w 0 = if w = u then 0 else 2 := by
      intro w
      by_cases hw : w = u <;> norm_num [crossBlue, liftCross, liftCrossWeight, hw]
    norm_num [heq] <;> omega
  · norm_num [crossBlue, liftCross, liftCrossWeight]
  · norm_num [crossBlue, liftCross, liftCrossWeight]
  · have h := sum_missing_one v
    have heq : ∀ w, crossBlue u v w 3 = if w = v then 0 else 2 := by
      intro w
      by_cases hw : w = v <;> norm_num [crossBlue, liftCross, liftCrossWeight, hw]
    norm_num [heq] <;> omega

theorem liftBlue_blue_new (i : Fin 4) :
    (liftBlue C u v).blue (.inr i) = freshBlue (Fintype.card V) i := by
  change (∑ X : V ⊕ Fin 4, if (liftGraph G u v).Adj (.inr i) X
      then 2 - (liftBlue C u v).weight (.inr i) X else 0) = _
  rw [Fintype.sum_sum_type]
  change ((∑ w : V, crossBlue u v w i) + (∑ j : Fin 4, innerBlue i j)) = _
  rw [sum_old_blue_new, sum_inner_blue]
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  fin_cases i <;> norm_num [freshBlue] <;> omega

theorem liftBlue_blue_first :
    (liftBlue C u v).blue (.inr 0) = 2 * Fintype.card V + 1 := by
  simpa [freshBlue] using liftBlue_blue_new C u v 0

theorem liftBlue_blue_last :
    (liftBlue C u v).blue (.inr 3) = 2 * Fintype.card V := by
  simpa [freshBlue] using liftBlue_blue_new C u v 3

private theorem extra_blue_sum (hne : u ≠ v) (x : V) :
    (∑ y : V, if x ≠ y ∧ link u v x y then (2 : ℕ) else 0) =
      if x = u ∨ x = v then 2 else 0 := by
  by_cases hx : x = u
  · subst x
    have heq : ∀ y, (u ≠ y ∧ link u v u y) ↔ y = v := by
      intro y
      simp only [link, true_and, hne, false_and, or_false]
      constructor
      · exact And.right
      · rintro rfl
        exact ⟨hne, rfl⟩
    simp [heq]
  · by_cases hy : x = v
    · subst x
      have heq : ∀ y, (v ≠ y ∧ link u v v y) ↔ y = u := by
        intro y
        simp only [link, true_and, hne.symm, false_and, false_or]
        constructor
        · exact And.right
        · rintro rfl
          exact ⟨hne.symm, rfl⟩
      simp [heq]
    · simp [link, hx, hy]

theorem liftBlue_blue_old (hne : u ≠ v) (hn : ¬ G.Adj u v) (x : V) :
    (liftBlue C u v).blue (.inl x) = C.blue x + 4 := by
  change (∑ X : V ⊕ Fin 4, if (liftGraph G u v).Adj (.inl x) X
      then 2 - (liftBlue C u v).weight (.inl x) X else 0) = _
  rw [Fintype.sum_sum_type]
  change ((∑ y : V, if G.Adj x y ∨ (x ≠ y ∧ link u v x y)
      then 2 - C.weight x y else 0) + (∑ i : Fin 4, crossBlue u v x i)) = _
  have hterm (y : V) : (if G.Adj x y ∨ (x ≠ y ∧ link u v x y)
      then 2 - C.weight x y else 0) =
      (if G.Adj x y then 2 - C.weight x y else 0) +
      (if x ≠ y ∧ link u v x y then 2 else 0) := by
    by_cases hl : x ≠ y ∧ link u v x y
    · have ho : ¬ G.Adj x y := by
        rcases hl.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn
        · exact fun h => hn h.symm
      simp [hl, ho, C.off x y ho]
    · simp [hl]
  simp only [hterm, Finset.sum_add_distrib, extra_blue_sum u v hne, sum_cross_blue u v hne]
  change C.blue x + _ + _ = _
  split <;> omega

end DoubledGraphs
