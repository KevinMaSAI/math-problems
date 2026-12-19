import MathProblems.TernarySixPalindromes.NineBitBound
import MathProblems.TernarySixPalindromes.OptimalLengths

namespace TernarySixPalindromes

/-- At odd depth the lost digit in each false singleton pays for any
insertion at its right boundary. -/
theorem tmIter_encoded_length_odd_le (s : ℕ) (ho : s % 2 = 1) (z : BinaryWord) :
    (encode (tmIter s z)).length ≤ z.length * rootLength s := by
  induction z with
  | nil =>
    have h : tmIter s [] = [] := List.head?_eq_none_iff.mp (tmIter_head_word s [])
    simp [h]
  | cons b z ih =>
    change (encode (tmIter s ([b] ++ z))).length ≤ (b :: z).length * rootLength s
    rw [tmIter_append, encode_append, List.length_append, List.length_append]
    have hb := boundary_length_le_one (tmIter s [b]) (tmIter s z)
    cases b
    · have h := tmIter_encoded_length_zero_exact s
      rw [ho] at h
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have h := tmIter_encoded_length s
      have hb' : boundary (tmIter s [true]) (tmIter s z) = [] := by
        simp [boundary, tmIter_last, ho]
      simp only [hb', List.length_nil, Nat.add_zero, List.length_cons,
        Nat.add_mul, Nat.one_mul, h]
      omega

private theorem fixed_scale_refined_core (s : ℕ) (hs : 0 < s) (W : Word)
    (hL : 8 * rootLength s + 6 * 2 ^ s + (if s % 2 = 0 then 4 else 0) ≤ W.length + 1)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have ha : 2 ≤ (2 : ℕ) ^ s :=
    Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hs
  have hrpos := rootLength_pos s
  have hnum := rootLength_exact_numerator s
  have hlarge : 19 ≤ W.length := by
    split at hL <;> omega
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W hlarge hf hp
  have hvf : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hf.factor hv)
  obtain ⟨z, hz, hdescent⟩ := exists_descent v hvf s
  have h9 : 9 ≤ z.length := by
    by_contra! hsmall
    obtain ⟨p, q, hsplit⟩ := factor_iff_exists.mp hz
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, tmIter_length] at hlen
    rw [Nat.mul_add] at hdescent
    have houter : p.length + q.length + 4 ≤ 4 * 2 ^ s := by
      rw [Nat.mul_comm (2 ^ s) 4] at hdescent
      omega
    have hcount := count10_bound z
    have hmul : z.length * rootLength s ≤ 8 * rootLength s :=
      Nat.mul_le_mul_right _ (by omega)
    have hin : (encode (tmIter s z)).length ≤
        8 * rootLength s + (if s % 2 = 0 then 4 else 0) := by
      split
      · rename_i he
        rw [tmIter_encoded_length_even s he]
        omega
      · rename_i ho
        have hz := tmIter_encoded_length_odd_le s (by omega) z
        omega
    have hl := encode_length_bound p
    have hr := encode_length_bound q
    have hb1 := encode_length_append_le p (tmIter s z ++ q)
    have hb2 := encode_length_append_le (tmIter s z) q
    have henc : (encode v).length ≤ (encode p).length +
        (encode (tmIter s z)).length + (encode q).length + 2 := by
      rw [hsplit, List.append_assoc]
      omega
    omega
  let w := z.take 9
  have hwl : w.length = 9 := List.length_take_of_le h9
  have hwz : IsFactor w z := factor_take 9 z
  have haw : AvoidsForbidden w := by
    intro p hp hpw
    exact avoidsForbidden_of_iterate_factor s hvf hz p hp (hpw.trans hwz)
  have hsub := (tmIter_factor s hwz).trans hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have hsq := tmIter_factor k (nine_letter_image_contains_square hwl haw)
  rw [tmIter_append] at hsq
  change IsFactor (tmIter k (tmIter 1 [true]) ++ tmIter k (tmIter 1 [true]))
    (tmIter k (tmIter 1 w)) at hsq
  rw [← tmIter_add, ← tmIter_add] at hsq
  have hsq' := hsq.trans hsub
  let u := encode (tmIter (k+1) [true])
  have hlen : u.length = rootLength (k+1) := tmIter_encoded_length _
  have hu : HasSquareRoot (encode v) u := by
    refine ⟨?_, encode_square (tmIter_head _ true) hsq'⟩
    intro he
    have hzero := congrArg List.length he
    rw [hlen] at hzero
    exact (Nat.ne_of_gt (rootLength_pos _)) hzero
  exact ⟨u.map e, transport_root e hu hv, by simpa using hlen⟩

/-- Improved sufficient threshold for every positive even scale. -/
theorem fixed_scale_even_refined (s : ℕ) (hs : 0 < s) (he : s % 2 = 0) (W : Word)
    (hL : 8 * rootLength s + 6 * 2 ^ s + 3 ≤ W.length)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s :=
  fixed_scale_refined_core s hs W (by simp only [he, ite_true]; omega) hf hp

/-- Improved sufficient threshold at every odd scale from three onward. For
scale one the existing length-33 result is stronger. -/
theorem fixed_scale_odd_refined (s : ℕ) (ho : s % 2 = 1) (W : Word)
    (hL : 8 * rootLength s + 6 * 2 ^ s ≤ W.length + 1)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s :=
  fixed_scale_refined_core s (by omega) W (by simp [ho, hL]) hf hp

end TernarySixPalindromes
