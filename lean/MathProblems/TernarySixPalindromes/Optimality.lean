import MathProblems.TernarySixPalindromes.OptimalThresholdQuantitative
import MathProblems.TernarySixPalindromes.OptimalCounterexamples
import MathProblems.TernarySixPalindromes.OptimalGeneral

namespace TernarySixPalindromes

theorem threshold_33_iff (N : ℕ) : Guarantee 33 N ↔ 10 ≤ N := by
  constructor
  · intro h
    by_contra hn
    exact not_guarantee_of_le_nine 33 N (by omega) h
  · exact proportional_square_33_from_10.mono le_rfl

theorem minimum_starting_length_33 : IsLeast {N : ℕ | Guarantee 33 N} 10 :=
  ⟨proportional_square_33_from_10, fun N hN => (threshold_33_iff N).mp hN⟩

theorem guarantee_iff_of_constant_ge_21 {C : ℕ} (hC : 21 ≤ C) (N : ℕ) :
    Guarantee C N ↔ 10 ≤ N := by
  constructor
  · intro h
    by_contra hn
    exact not_guarantee_of_le_nine C N (by omega) h
  · exact proportional_square_21_from_10.mono hC

theorem guarantee_iff_of_threshold_le_20 (C : ℕ) {N : ℕ} (hN : N ≤ 20) :
    Guarantee C N ↔ 10 ≤ N ∧ 21 ≤ C := by
  constructor
  · intro h
    have hN' : 10 ≤ N := by
      by_contra hn
      exact not_guarantee_of_le_nine C N (by omega) h
    have hC : 21 ≤ C := by
      by_contra hc
      exact not_guarantee_of_le_twenty C N (by omega) hN h
    exact ⟨hN', hC⟩
  · rintro ⟨hmin, hC⟩
    exact (guarantee_iff_of_constant_ge_21 hC N).mpr hmin

theorem optimal_integer_constant (C : ℕ) : Guarantee C 10 ↔ 21 ≤ C := by
  simpa using guarantee_iff_of_threshold_le_20 C (N := 10) (by decide)

theorem minimum_integer_constant : IsLeast {C : ℕ | Guarantee C 10} 21 :=
  ⟨proportional_square_21_from_10, fun C hC => (optimal_integer_constant C).mp hC⟩

theorem optimal_starting_length (N : ℕ) : Guarantee 21 N ↔ 10 ≤ N :=
  guarantee_iff_of_constant_ge_21 le_rfl N

theorem minimum_starting_length : IsLeast {N : ℕ | Guarantee 21 N} 10 :=
  ⟨proportional_square_21_from_10, fun N hN => (optimal_starting_length N).mp hN⟩

theorem optimal_parameters :
    Guarantee 21 10 ∧ IsLeast {N : ℕ | Guarantee 21 N} 10 ∧
      IsLeast {C : ℕ | Guarantee C 10} 21 :=
  ⟨proportional_square_21_from_10, minimum_starting_length, minimum_integer_constant⟩

end TernarySixPalindromes
