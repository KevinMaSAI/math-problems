import MathProblems.TernarySixPalindromes.OptimalThresholdQuantitative
import MathProblems.TernarySixPalindromes.OptimalFinite

namespace TernarySixPalindromes

/-- The length-ten and length-twenty-one searches bridge the large-scale bound. -/
theorem proportional_square_29_from_10 : Guarantee 29 10 := by
  intro W hL hf hp
  by_cases hsmall : W.length < 29
  · obtain ⟨s, U, hU, hlen⟩ := exists_prescribed_square_from_10 W hL hf hp
    have hpos := rootLength_pos s
    exact ⟨s, U, hU, hlen, by omega⟩
  by_cases hlarge : 33 ≤ W.length
  · exact proportional_square_29_from_33 W hlarge hf hp
  obtain ⟨U, hU, hlen⟩ := square_root_three_or_five (w := W) (by omega) hf hp
  rcases hlen with h3 | h5
  · exact ⟨1, U, hU, h3.trans (by decide), by omega⟩
  · exact ⟨2, U, hU, h5.trans (by decide), by omega⟩

end TernarySixPalindromes
