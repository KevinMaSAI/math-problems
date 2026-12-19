import MathProblems.TernarySixPalindromes.ForbiddenData
import MathProblems.TernarySixPalindromes.Encoding
import MathProblems.TernarySixPalindromes.Morphism

namespace TernarySixPalindromes

/-- A prefix of a period word closes the same period after two copies. -/
theorem period_append_append_of_prefix {α : Type*} {a q : List α} (h : a <+: q) :
    (q ++ q ++ a).HasPeriod q.length := by
  rw [List.HasPeriod, List.append_assoc, List.take_left]
  simpa only [← List.append_assoc] using
    (List.prefix_append_right_inj (q ++ q)).2 (h.trans (List.prefix_append q a))

private theorem forbidden_form {b : BinaryWord} (hb : b ∈ forbiddenBinary) :
    ∃ d : Bool, ∃ t : BinaryWord,
      t.length ≤ 2 ∧ b = (d :: t) ++ (d :: t) ++ [d] := by
  simp only [forbiddenBinary, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h | h | h | h | h | h
  · exact ⟨false, [], by decide, h⟩
  · exact ⟨true, [], by decide, h⟩
  · exact ⟨false, [true], by decide, h⟩
  · exact ⟨true, [false], by decide, h⟩
  · exact ⟨true, [false, false], by decide, h⟩
  · exact ⟨false, [true, true], by decide, h⟩

-- Every single-letter depth-two block has an insertion. Summing over
-- the blocks is a lower bound, since seams can only add letters.
private theorem encode_tm_two_lower (w : BinaryWord) :
    5 * (tmIter 2 w).length ≤ 4 * (encode (tmIter 2 w)).length := by
  induction w with
  | nil => decide
  | cons b w ih =>
      have hsplit : tmIter 2 (b :: w) = tmIter 2 [b] ++ tmIter 2 w :=
        tmIter_append 2 [b] w
      have hb : 5 * (tmIter 2 [b]).length ≤ 4 * (encode (tmIter 2 [b])).length := by
        cases b <;> decide
      rw [hsplit, encode_append]
      simp only [List.length_append]
      omega

private theorem shifted_single_lower (r : ℕ) (d : Bool) (hr : 2 ≤ r) :
    5 * 2 ^ r ≤ 4 * (encode (tmIter r [d])).length := by
  have hpow : (tmIter r [d]).length = 2 ^ r := by
    simp [tmIter_length]
  rw [← hpow]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [tmIter_add]
  exact encode_tm_two_lower _

private def forbiddenSeeds : List (Bool × BinaryWord) :=
  [(false, []), (true, []), (false, [true]), (true, [false]),
    (true, [false, false]), (false, [true, true])]

private def seamLengths (r : ℕ) : List (ℕ × ℕ) :=
  forbiddenSeeds.map fun (d, t) =>
    let z := tmIter r (d :: t)
    ((encode z ++ boundary z z).length, (encode (tmIter r [d])).length)

/-- Checked period-block and final-prefix lengths at the first three depths,
in the order of `forbiddenBinary`. -/
theorem small_forbidden_lengths :
    forbiddenSeeds.map (fun (d, t) => (d :: t) ++ (d :: t) ++ [d]) = forbiddenBinary ∧
    seamLengths 0 = [(1,1), (1,1), (3,1), (3,1), (4,1), (4,1)] ∧
    seamLengths 1 = [(3,2), (3,3), (5,2), (5,3), (8,3), (8,2)] ∧
    seamLengths 2 = [(5,5), (5,5), (11,5), (11,5), (16,5), (16,5)] := by decide

-- The six patterns at each of depths zero and one use the explicit
-- period witnesses below. Each predicate is checked by kernel reduction.
private theorem encode_image_bad_small (b : BinaryWord) (hb : b ∈ forbiddenBinary)
    (r : ℕ) (hr : r < 2) :
    ∃ p : ℕ, 0 < p ∧ (encode (tmIter r b)).HasPeriod p ∧
      9 * p ≤ 4 * (encode (tmIter r b)).length := by
  have hr' : r = 0 ∨ r = 1 := by omega
  simp only [forbiddenBinary, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hr' with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨1, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨3, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨3, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨4, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨4, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨3, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨3, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨5, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨5, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨8, by decide, by unfold List.HasPeriod; decide, by decide⟩
  · exact ⟨8, by decide, by unfold List.HasPeriod; decide, by decide⟩

/-- Every encoded iterated image of a forbidden binary factor violates the
strict ternary exponent bound. The period may be nonminimal. -/
theorem encode_forbidden_iter_has_large_period (r : ℕ) {b : BinaryWord}
    (hb : b ∈ forbiddenBinary) :
    ∃ p : ℕ, 0 < p ∧ (encode (tmIter r b)).HasPeriod p ∧
      9 * p ≤ 4 * (encode (tmIter r b)).length := by
  by_cases hr : r < 2
  · exact encode_image_bad_small b hb r hr
  obtain ⟨d, t, ht, rfl⟩ := forbidden_form hb
  let x := tmIter r [d]
  let z := tmIter r (d :: t)
  let q := encode z ++ boundary z z
  let a := encode x
  have hza : z = x ++ tmIter r t := tmIter_append r [d] t
  have hxhead : x.head? = some d := tmIter_head r d
  have hzhead : z.head? = some d := by
    rw [hza, List.head?_append]
    simp [hxhead]
  have hbnd : boundary z x = boundary z z := by
    unfold boundary
    rw [hxhead, hzhead]
  -- The two seams see the same initial digit and hence insert the same word.
  have hqeq : encode (tmIter r ((d :: t) ++ (d :: t) ++ [d])) = q ++ q ++ a := by
    rw [tmIter_append, tmIter_append]
    change encode ((z ++ z) ++ x) = q ++ q ++ a
    rw [List.append_assoc, encode_append, encode_append z x, hbnd]
    have hbb : boundary z (z ++ x) = boundary z z := by
      unfold boundary
      rw [List.head?_append, hzhead]
      rfl
    rw [hbb]
    simp [q, a, List.append_assoc]
  have haq : a <+: q := by
    dsimp [a, q]
    rw [hza, encode_append]
    exact ⟨boundary x (tmIter r t) ++ encode (tmIter r t) ++
      boundary (x ++ tmIter r t) (x ++ tmIter r t), by simp [List.append_assoc]⟩
  have hlz : z.length ≤ 3 * 2^r := by
    simp only [z, tmIter_length, List.length_cons]
    calc
      _ ≤ 2^r * 3 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _
  have hbndLen : (boundary z z).length ≤ 1 := by
    unfold boundary
    split <;> decide
  -- Write m = 2^r. At most half of z contributes insertions, plus one seam.
  have hqu : 2 * q.length ≤ 9 * 2^r + 2 := by
    have hu := encode_length_bound z
    simp only [q, List.length_append]
    omega
  have hal : 5 * 2^r ≤ 4 * a.length := shifted_single_lower r d (by omega)
  have hm : 4 ≤ 2^r := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
  have hqpos : 0 < q.length := by
    have hp := List.IsPrefix.length_le haq
    omega
  refine ⟨q.length, hqpos, ?_, ?_⟩
  · rw [hqeq]
    exact period_append_append_of_prefix haq
  · rw [hqeq]
    simp only [List.length_append]
    omega

/-- All desubstitution levels avoid the same six factors, because an
occurrence at level `r` would induce an offending period in the original
encoded word. -/
theorem avoidsForbidden_of_iterate_factor {v z : BinaryWord} (r : ℕ)
    (hfree : NineFourthFree (encode v)) (hz : IsFactor (tmIter r z) v) :
    AvoidsForbidden z := by
  intro b hb h
  obtain ⟨p, hpos, hper, hlen⟩ := encode_forbidden_iter_has_large_period r hb
  have hf : IsFactor (encode (tmIter r b)) (encode v) :=
    encode_factor ((tmIter_factor r h).trans hz)
  exact (Nat.not_lt_of_ge hlen) (hfree _ hf p hpos hper)

end TernarySixPalindromes
