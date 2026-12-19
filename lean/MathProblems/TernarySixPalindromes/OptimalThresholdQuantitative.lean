import MathProblems.TernarySixPalindromes.OptimalThreshold
import MathProblems.TernarySixPalindromes.NineBitBound

namespace TernarySixPalindromes

/-- The proportional constant 33 applies from length ten. -/
theorem proportional_square_33_from_10 : Guarantee 33 10 := by
  intro W hL hf hp
  by_cases h33 : W.length < 33
  · obtain ⟨s, U, hU, hlen⟩ := exists_prescribed_square_from_10 W hL hf hp
    have hpos := rootLength_pos s
    exact ⟨s, U, hU, hlen, by omega⟩
  · exact proportional_square_33 W (by omega) hf hp

/-- The shifted depth bound yields constant 29 once the length reaches 33. -/
theorem proportional_square_29_from_33 : Guarantee 29 33 := by
  intro W hL hf hp
  obtain ⟨s, hlow, hhigh⟩ := exists_power_bracket 18 (W.length + 3) (by decide) (by omega)
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hhigh
    omega
  obtain ⟨U, hU, hlen⟩ := fixed_scale_18_shifted s hs W hlow hf hp
  refine ⟨s, U, hU, hlen, ?_⟩
  by_cases he : s = 1
  · subst s
    have hpow : (2 : Nat)^1 = 2 := by decide
    have hroot : rootLength 1 = 3 := by decide
    rw [hpow] at hhigh
    omega
  · have h4 : 4 ≤ (2 : Nat)^s := by
      exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ s by omega)
    have hexact := rootLength_exact_numerator s
    have hlo : 4 * 2 ^ s ≤ 3 * rootLength s + 1 := by
      split at hexact <;> omega
    have hpos := rootLength_pos s
    omega

end TernarySixPalindromes
