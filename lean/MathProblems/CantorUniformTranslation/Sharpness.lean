import MathProblems.CantorUniformTranslation.Main
import MathProblems.CantorUniformTranslation.Witness

/-! Optimality for the supplied translation, not across possible shifts. -/

noncomputable section

namespace CantorUniformTranslation

open CantorPalindrome

/-- Among uniform bounds for this fixed shift, 145 is the least. -/
theorem fixed_shift_cap_iff (k : ℕ) :
    FixedShiftCap (translation : ℝ) k ↔ 145 ≤ k :=
  fixedShiftCap_iff_of_bound explicit_uniform_cap_145_all k

/-- The same least bound applies even when only irrational inputs are tested. -/
theorem fixed_shift_irrational_cap_iff (k : ℕ) :
    (∀ x : ℝ, x ∈ cantorSet → Irrational x →
      PalindromeBound (ternaryDigits (x + (translation : ℝ))) k) ↔ 145 ≤ k := by
  constructor
  · intro h
    obtain ⟨x, hx, hi, hp⟩ := exists_irrational_attainment
    exact h x hx hi 93 145 hp
  · intro hk x hx _hi s L hp
    exact (explicit_uniform_cap_145_all x hx s L hp).trans hk

end CantorUniformTranslation
