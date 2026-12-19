import Mathlib.Basic.Real.Basic
import MathProblems.TernarySixPalindromes.Optimality
import MathProblems.TernarySixPalindromes.OptimalNonstrict

namespace TernarySixPalindromes

/-- Strict bound with real coefficients and the same prescribed roots. -/
def GuaranteeReal (C : ℝ) (N : ℕ) : Prop :=
  ∀ W : Word, N ≤ W.length → NineFourthFree W → AtMostSixPalindromes W →
    ∃ s : ℕ, ∃ U : Word,
      HasSquareRoot W U ∧ U.length = rootLength s ∧
      (W.length : ℝ) < C * (U.length : ℝ)

theorem no_real_guarantee_of_le_twenty (C : ℝ) {N : ℕ}
    (hC : C ≤ 20) (hN : N ≤ 20) : ¬ GuaranteeReal C N := by
  intro h
  obtain ⟨s, u, hu, hlen, hlt⟩ := h W20 (by simpa using hN) w20_free w20_six
  have h1 : u.length = 1 := w20_prescribed_square_root_length hu hlen
  rw [w20_length, h1] at hlt
  norm_num at hlt
  exact (not_lt_of_ge hC) hlt

theorem guarantee_real_iff (C : ℝ) : GuaranteeReal C 10 ↔ 20 < C := by
  constructor
  · intro h
    by_contra hC
    exact no_real_guarantee_of_le_twenty C (le_of_not_gt hC) (by decide) h
  · intro hC W hW hf hp
    obtain ⟨s, u, hu, hlen, hle⟩ := prescribed_square_nonstrict_20_from_10 W hW hf hp
    have hn : 0 < u.length := List.length_pos_iff.mpr hu.1
    have hn' : (0 : ℝ) < u.length := by exact_mod_cast hn
    refine ⟨s, u, hu, hlen, ?_⟩
    calc
      (W.length : ℝ) ≤ 20 * (u.length : ℝ) := by exact_mod_cast hle
      _ < C * (u.length : ℝ) := mul_lt_mul_of_pos_right hC hn'

theorem real_coefficient_infimum_set :
    {C : ℝ | GuaranteeReal C 10} = Set.Ioi 20 := by
  ext C
  exact guarantee_real_iff C

end TernarySixPalindromes
