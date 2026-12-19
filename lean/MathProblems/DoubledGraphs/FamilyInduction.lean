import MathProblems.DoubledGraphs.LiftLegality
import MathProblems.DoubledGraphs.CycleChordLift
import MathProblems.DoubledGraphs.BaseCases

namespace DoubledGraphs

/-- The marked closing nonedge can be lifted again after two steps in the parameter. -/
theorem family_step {k : ℕ} (hk : 2 ≤ k) (C : Coloring (familyGraph k))
    (hC : C.Legal) (hb : C.blue (closingLast k) ≠ C.blue 0) :
    ∃ D : Coloring (familyGraph (k+2)), D.Legal ∧
      D.blue (closingLast (k+2)) ≠ D.blue 0 := by
  let u := closingLast k
  let v : Fin (2*k+1) := 0
  have hne : u ≠ v := closingLast_ne_zero hk
  have hn : ¬ (familyGraph k).Adj u v := family_closing_nonadj hk
  have hc : 3 ≤ Fintype.card (Fin (2*k+1)) := by simp; omega
  have hcap := family_degree_cap hk
  let E := liftBlue C u v
  have hE : E.Legal := liftBlue_legal C u v hne hn hcap hc hC hb
  have hclose : E.blue (.inr 3) ≠ E.blue (.inl v) := by
    rw [show E.blue (.inr 3) = 2 * Fintype.card (Fin (2*k+1)) from
      liftBlue_blue_last C u v,
      show E.blue (.inl v) = C.blue v + 4 from liftBlue_blue_old C u v hne hn v]
    have h := C.red_add_blue v
    have hh := hcap v
    omega
  let e := familyLiftIso hk
  refine ⟨E.transport e, E.transport_legal e hE, ?_⟩
  have H := (Coloring.transport_blue E e (.inr 3))
  have I := (Coloring.transport_blue E e (.inl v))
  rw [show e (.inr 3) = closingLast (k+2) from familyLiftIso_last hk] at H
  rw [show e (.inl v) = 0 from familyLiftIso_zero hk] at I
  simpa only [H, I] using hclose

/-- Strengthening of the manuscript: both residue classes of k are covered. -/
theorem family_all_with_interface (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : Coloring (familyGraph k), C.Legal ∧ C.blue (closingLast k) ≠ C.blue 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h₂ : k = 2
    · subst k
      exact base2_exists
    by_cases h₃ : k = 3
    · subst k
      exact base3_exists
    have hsub : k-2 < k := by omega
    have hge : 2 ≤ k-2 := by omega
    obtain ⟨C, hC, hb⟩ := ih (k-2) hsub hge
    let P (m : ℕ) : Prop :=
      ∃ D : Coloring (familyGraph m), D.Legal ∧ D.blue (closingLast m) ≠ D.blue 0
    have hstep : P (k - 2 + 2) := family_step hge C hC hb
    exact Eq.mp (congrArg P (Nat.sub_add_cancel hk)) hstep

theorem family_all (k : ℕ) (hk : 2 ≤ k) : ∃ C : Coloring (familyGraph k), C.Legal := by
  obtain ⟨C, hC, _⟩ := family_all_with_interface k hk
  exact ⟨C, hC⟩

/-- The original odd-parameter theorem. -/
theorem family_odd (k : ℕ) (hk : 3 ≤ k) (_ : Odd k) :
    ∃ C : Coloring (familyGraph k), C.Legal :=
  family_all k (by omega)

end DoubledGraphs

namespace DoubledGraphs

@[simp] theorem family_order (k : ℕ) : Fintype.card (Fin (2*k+1)) = 2*k+1 := by
  simp

end DoubledGraphs
