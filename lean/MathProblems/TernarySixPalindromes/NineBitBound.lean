import MathProblems.TernarySixPalindromes.ImprovedBound
namespace TernarySixPalindromes
private def binaryCandidates : Nat → List BinaryWord
  | 0 => [[]]
  | n+1 => (binaryCandidates n).flatMap fun w => [false::w,true::w]

private theorem mem_binaryCandidates (w : BinaryWord) : w ∈ binaryCandidates w.length := by
  induction w with
  | nil => simp [binaryCandidates]
  | cons b w ih =>
    simp only [List.length_cons, binaryCandidates, List.mem_flatMap]
    exact ⟨w, ih, by cases b <;> simp⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem nineBitCheck :
    (binaryCandidates 9).all (fun w =>
      forbiddenBinary.any (fun b => b.isInfixOf_internal w) ||
      (tm [true] ++ tm [true]).isInfixOf_internal (tm w)) = true := by decide

theorem nine_letter_image_contains_square {w : BinaryWord} (hl : w.length = 9)
    (h : AvoidsForbidden w) : IsFactor (tm [true] ++ tm [true]) (tm w) := by
  have hm := mem_binaryCandidates w
  rw [hl] at hm
  have hc := List.all_eq_true.mp nineBitCheck w hm
  have hf : forbiddenBinary.any (fun b => b.isInfixOf_internal w) = false := by
    apply List.any_eq_false.mpr
    intro b hb hi
    exact h b hb (List.isInfixOf_internal_iff_isInfix.mp hi)
  rw [hf, Bool.false_or] at hc
  exact List.isInfixOf_internal_iff_isInfix.mp hc

/-- Every positive scale is guaranteed from length `18 * 2^s - 3`.
Nine letters suffice at descent depth `s`, by the finite local check. -/
theorem fixed_scale_18_shifted (s : Nat) (hs : 0 < s) (W : Word)
    (hL : 18 * 2 ^ s ≤ W.length + 3) (hfree : NineFourthFree W)
    (hpal : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have hp : 2 ≤ (2 : Nat)^s := by
    have h : 2^1 ≤ (2 : Nat)^s := Nat.pow_le_pow_right (by decide) (by omega)
    exact h
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hfree hpal
  have hf : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hfree.factor hv)
  have hb := encode_length_bound v
  have hn : 12 * 2^s < v.length + 4 := by omega
  obtain ⟨z, hz, hlen⟩ := exists_descent v hf s
  have h9 : 9 ≤ z.length := by
    by_contra! hsmall
    have h12 : 2^s*(z.length+4) ≤ 2^s*12 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm 12] at hn
    omega
  let w := z.take 9
  have hwl : w.length = 9 := List.length_take_of_le h9
  have hwz : IsFactor w z := factor_take 9 z
  have havoids : AvoidsForbidden w := by
    intro p hp hfac
    exact avoidsForbidden_of_iterate_factor s hf hz p hp (hfac.trans hwz)
  have hwv := (tmIter_factor s hwz).trans hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have hsq := tmIter_factor k (nine_letter_image_contains_square hwl havoids)
  rw [tmIter_append] at hsq
  change IsFactor (tmIter k (tmIter 1 [true]) ++ tmIter k (tmIter 1 [true]))
    (tmIter k (tmIter 1 w)) at hsq
  rw [← tmIter_add, ← tmIter_add] at hsq
  have hsq' := hsq.trans hwv
  let u := encode (tmIter (k+1) [true])
  have hul : u.length = rootLength (k+1) := tmIter_encoded_length _
  have hu : HasSquareRoot (encode v) u := by
    refine ⟨?_, encode_square (tmIter_head _ true) hsq'⟩
    intro he
    have hlen := congrArg List.length he
    rw [hul] at hlen
    exact (Nat.ne_of_gt (rootLength_pos _)) hlen
  exact ⟨u.map e, transport_root e hu hv, by simpa using hul⟩

/-- A strict proportional bound with constant 33, valid from length nineteen. -/
theorem proportional_square_33 (W : Word)
    (hL : 19 ≤ W.length) (hfree : NineFourthFree W) (hpal : AtMostSixPalindromes W) :
    ∃ s : Nat, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 33 * U.length := by
  by_cases hw : W.length < 33
  · obtain ⟨u, hu, hlen⟩ := fixed_scale_zero_from_19 W hL hfree hpal
    have hz : rootLength 0 = 1 := by decide
    exact ⟨0, u, hu, hlen, by omega⟩
  obtain ⟨s, hlow, hhigh⟩ := exists_power_bracket 18 (W.length+3) (by decide) (by omega)
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hhigh
    omega
  obtain ⟨u, hu, hlen⟩ := fixed_scale_18_shifted s hs W hlow hfree hpal
  have hh := rootLength_exact_numerator s
  have hpos : 0 < (2 : Nat)^s := Nat.two_pow_pos s
  have hlo : 4 * 2 ^ s ≤ 3 * rootLength s + 1 := by
    split at hh <;> omega
  exact ⟨s, u, hu, hlen, by omega⟩

end TernarySixPalindromes
