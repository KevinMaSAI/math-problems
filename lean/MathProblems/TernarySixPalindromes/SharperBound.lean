import MathProblems.TernarySixPalindromes.ImprovedBound

namespace TernarySixPalindromes

/-- At depth three, the image of every two-letter word contains the square
of the image of `true` at depth one. The four pairs are checked explicitly. -/
theorem two_letter_image_contains_square (b c : Bool) :
    IsFactor (tm [true] ++ tm [true]) (tmIter 3 [b,c]) := by
  cases b <;> cases c
  · exact ⟨[false,true], [false,true,false,true,true,false,true,false,false,true], rfl⟩
  · exact ⟨[false,true], [false,true,true,false,false,true,false,true,true,false], rfl⟩
  · exact ⟨[true,false,false,true,false,true,true,false,false,true], [false,true], rfl⟩
  · exact ⟨[true,false,false,true,false,true], [false,true,false,true,true,false], rfl⟩

theorem exists_iterated_pair (v : BinaryWord) (hf : NineFourthFree (encode v))
    (r : Nat) (hsize : 5 * 2 ^ r < v.length + 4) :
    ∃ b c : Bool, IsFactor (tmIter r [b,c]) v := by
  obtain ⟨z, hz, hlen⟩ := exists_descent v hf r
  have htwo : 2 ≤ z.length := by
    by_contra! h
    have hupper : 2^r * (z.length+4) ≤ 2^r * 5 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm 5] at hsize
    omega
  obtain _ | ⟨b, _ | ⟨c, rest⟩⟩ := z
  · simp at htwo
  · simp at htwo
  · have hp : IsFactor [b,c] (b::c::rest) := factor_iff_exists.mpr ⟨[], rest, rfl⟩
    exact ⟨b, c, (tmIter_factor r hp).trans hz⟩

/-- Every positive square-root scale is guaranteed once the input length
is at least `30 * 2^s - 3`. -/
theorem fixed_scale_30_shifted (s : Nat) (hs : 0 < s) (W : Word)
    (hL : 30 * 2 ^ s ≤ W.length + 3) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have hp : 0 < (2 : Nat)^s := Nat.two_pow_pos s
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hfree hpal
  have hf : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hfree.factor hv)
  have hb := encode_length_bound v
  have hpower : 5 * 2^(s+2) = 20 * 2^s := by
    rw [Nat.pow_add]
    simp only [show (2 : Nat)^2 = 4 by decide]
    omega
  have hn : 5 * 2^(s+2) < v.length + 4 := by rw [hpower]; omega
  obtain ⟨b, c, hbc⟩ := exists_iterated_pair v hf (s+2) hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have hsquare := tmIter_factor k (two_letter_image_contains_square b c)
  rw [tmIter_append] at hsquare
  change IsFactor (tmIter k (tmIter 1 [true]) ++ tmIter k (tmIter 1 [true]))
    (tmIter k (tmIter 3 [b,c])) at hsquare
  rw [← tmIter_add, ← tmIter_add] at hsquare
  have hf' := hsquare.trans hbc
  let u := encode (tmIter (k+1) [true])
  have hul : u.length = rootLength (k+1) := tmIter_encoded_length _
  have hu : HasSquareRoot (encode v) u := by
    refine ⟨?_, encode_square (tmIter_head _ true) hf'⟩
    intro he
    have hlen := congrArg List.length he
    rw [hul] at hlen
    exact (Nat.ne_of_gt (rootLength_pos _)) hlen
  exact ⟨u.map e, transport_root e hu hv, by simpa using hul⟩

/-- The refined square-root constant 57 holds from the structural threshold. -/
theorem proportional_square_57 (W : Word)
    (hL : 19 ≤ W.length) (hfree : NineFourthFree W) (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 57 * U.length := by
  by_cases hw : W.length < 57
  · obtain ⟨u, hu, hlen⟩ := fixed_scale_zero_from_19 W hL hfree hpal
    have hz : rootLength 0 = 1 := by decide
    exact ⟨0, u, hu, hlen, by omega⟩
  obtain ⟨s, hlow, hhigh⟩ := exists_power_bracket 30 (W.length+3) (by decide) (by omega)
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hhigh
    omega
  obtain ⟨u, hu, hlen⟩ := fixed_scale_30_shifted s hs W hlow hfree hpal
  have hh := rootLength_exact_numerator s
  have hpos : 0 < (2 : Nat)^s := Nat.two_pow_pos s
  have hlo : 4 * 2 ^ s ≤ 3 * rootLength s + 1 := by
    split at hh <;> omega
  exact ⟨s, u, hu, hlen, by omega⟩

end TernarySixPalindromes
