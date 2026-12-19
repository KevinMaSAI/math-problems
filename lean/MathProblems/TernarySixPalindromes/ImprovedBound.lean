import MathProblems.TernarySixPalindromes.Main

namespace TernarySixPalindromes

/-- Refined length threshold using the tighter trimming estimate. -/
theorem fixed_scale_shifted (s : Nat) (W : Word)
    (hL : 48 * 2 ^ s ≤ W.length + 3) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have hpos : 0 < (2 : Nat)^s := Nat.pow_pos (by decide)
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hfree hpal
  have hf : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hfree.factor hv)
  have he := encode_length_bound v
  have hn : 4 * 2 ^ (s+3) < v.length + 4 := by
    rw [scale_power]
    omega
  obtain ⟨u, hu, hlen⟩ := encoded_has_explicit_square v hf s hn
  exact ⟨u.map e, transport_root e hu hv, by simpa using hlen⟩

theorem fixed_scale_48 (s : Nat) (W : Word)
    (hL : 48 * 2 ^ s ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s :=
  fixed_scale_shifted s W (by omega) hfree hpal

theorem proportional_square_93 (W : Word)
    (hL : 45 ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 93 * U.length := by
  obtain ⟨s, hlow, hhigh⟩ := exists_power_bracket 48 (W.length+3) (by decide) (by omega)
  obtain ⟨u, hu, hlen⟩ := fixed_scale_shifted s W hlow hfree hpal
  have hpos : 0 < (2 : Nat)^s := Nat.pow_pos (by decide)
  have hh := rootLength_exact_numerator s
  have hroot : 4 * 2 ^ s ≤ 3 * rootLength s + 1 := by
    by_cases hs : s % 2 = 0 <;> simp only [hs, ite_true, ite_false] at hh <;> omega
  exact ⟨s, u, hu, hlen, by omega⟩

theorem proportional_square_96 (W : Word)
    (hL : 48 ≤ W.length) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 96 * U.length := by
  obtain ⟨s, u, hu, hlen, hlt⟩ := proportional_square_93 W (by omega) hfree hpal
  exact ⟨s, u, hu, hlen, by omega⟩

/-- A doubled letter already supplies the smallest scale at length nineteen. -/
theorem fixed_scale_zero_from_19 (W : Word)
    (hL : 19 ≤ W.length) (hfree : NineFourthFree W) (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength 0 := by
  obtain ⟨_, a, _, _, ha, _⟩ := structural_of_length hL hfree hpal
  exact ⟨[a], ⟨by simp, ha⟩, rfl⟩

/-- Below forty-five the structural certificate alone gives a long enough root. -/
theorem proportional_square_93_from_19 (W : Word)
    (hL : 19 ≤ W.length) (hfree : NineFourthFree W) (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 93 * U.length := by
  by_cases h : 45 ≤ W.length
  · exact proportional_square_93 W h hfree hpal
  · obtain ⟨u, hu, hlen⟩ := fixed_scale_zero_from_19 W hL hfree hpal
    have hz : rootLength 0 = 1 := by decide
    exact ⟨0, u, hu, hlen, by omega⟩

end TernarySixPalindromes
