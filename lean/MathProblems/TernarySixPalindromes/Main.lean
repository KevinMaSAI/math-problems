import MathProblems.TernarySixPalindromes.Reduction
import MathProblems.TernarySixPalindromes.Descent

namespace TernarySixPalindromes

/-- The explicit fixed scale in the manuscript's length regime. -/
theorem fixed_scale_64 (s : Nat) (W : Word)
    (hL : 64 * 2 ^ s ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have hpos : 0 < (2 : Nat)^s := Nat.pow_pos (by decide)
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hfree hpal
  have hf : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hfree.factor hv)
  have he := encode_length_bound v
  have hn : W.length ≤ 2 * v.length := by omega
  obtain ⟨u, hu, hlen⟩ := encoded_has_explicit_square v hf s (original_scale_sufficient hL hn)
  exact ⟨u.map e, transport_root e hu hv, by simpa using hlen⟩

theorem proportional_square_explicit (W : Word)
    (hL : 64 ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 128 * U.length := by
  obtain ⟨s, hlow, hhigh⟩ := exists_power_bracket 64 W.length (by decide) hL
  obtain ⟨u, hu, hlen⟩ := fixed_scale_64 s W hlow hfree hpal
  have hpow := rootLength_ge_pow s
  exact ⟨s, u, hu, hlen, by omega⟩

theorem proportional_square (W : Word)
    (hL : 64 ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ W.length < 128 * U.length := by
  obtain ⟨_, u, hu, _, hlt⟩ := proportional_square_explicit W hL hfree hpal
  exact ⟨u, hu, hlt⟩

theorem every_fixed_scale (s : Nat) :
    ∃ N : Nat, ∀ W : Word, N ≤ W.length → NineFourthFree W →
      AtMostSixPalindromes W → ∃ U : Word, HasSquareRoot W U ∧
        U.length = rootLength s :=
  ⟨64 * 2 ^ s, fixed_scale_64 s⟩

end TernarySixPalindromes
