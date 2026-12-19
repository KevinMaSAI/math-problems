import MathProblems.CantorUniformTranslation.Main
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Conditional arithmetic consequence only; the unbounded-palindrome premise is not proved here. -/

namespace CantorUniformTranslation

open CantorPalindrome

/-- Translating an algebraic real by a rational number preserves algebraicity. -/
theorem isAlgebraic_add_rational {x : ℝ} (hx : IsAlgebraic ℚ x) (q : ℚ) :
    IsAlgebraic ℚ (x + (q : ℝ)) := by
  obtain ⟨p, hp, hroot⟩ := hx
  refine ⟨p.comp (Polynomial.X + Polynomial.C (-q)),
    Polynomial.comp_X_add_C_ne_zero_iff.mpr hp, ?_⟩
  rw [Polynomial.aeval_comp]
  have he : (algebraMap ℚ ℝ) q = (q : ℝ) := rfl
  simpa only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_neg, he,
    add_neg_cancel_right] using hroot

/-- If all real algebraic irrationals have unbounded canonical ternary palindromes,
then the classical Cantor set contains no real algebraic irrational. -/
theorem no_algebraic_irrational_cantor_of_unbounded_palindromes
    (h : ∀ z : ℝ, IsAlgebraic ℚ z → Irrational z → ∀ m : ℕ,
      ∃ s L : ℕ, m ≤ L ∧ PalindromeAt (ternaryDigits z) s L) :
    ¬ ∃ x : ℝ, x ∈ cantorSet ∧ IsAlgebraic ℚ x ∧ Irrational x := by
  rintro ⟨x, hx, ha, hi⟩
  obtain ⟨s, L, hlen, hpal⟩ :=
    h _ (isAlgebraic_add_rational ha translation) (hi.add_ratCast translation) 146
  have hbound := explicit_uniform_cap_145 x hx hi s L hpal
  omega

end CantorUniformTranslation
