import MathProblems.TernarySixPalindromes.RootLength

namespace TernarySixPalindromes

theorem boundary_length_le_one (u v : BinaryWord) :
    (boundary u v).length ≤ 1 := by
  unfold boundary
  split <;> simp

/-- The zero-letter image has one less insertion exactly at odd depths. -/
theorem tmIter_encoded_length_zero_exact (s : ℕ) :
    (encode (tmIter s [false])).length + s % 2 = rootLength s := by
  rw [← tmIter_encoded_length, encode_length, encode_length]
  simp only [tmIter_length, List.length_singleton, Nat.mul_one]
  have h := (tmIter_count10_exact s).1
  omega

theorem tmIter_encoded_length_single_even (s : ℕ) (hs : s % 2 = 0) (b : Bool) :
    (encode (tmIter s [b])).length = rootLength s := by
  cases b
  · simpa only [hs, Nat.add_zero] using tmIter_encoded_length_zero_exact s
  · exact tmIter_encoded_length s

/-- The morphism preserves the first letter of a nonempty word. -/
theorem tmIter_head_word (s : ℕ) (z : BinaryWord) : (tmIter s z).head? = z.head? := by
  cases z with
  | nil =>
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [tmIter_succ]
      have he : tmIter s [] = [] := List.head?_eq_none_iff.mp ih
      rw [he]
      rfl
  | cons b zs =>
    change (tmIter s ([b] ++ zs)).head? = some b
    rw [tmIter_append, List.head?_append, tmIter_head]
    rfl

/-- At an even depth each singleton-to-word boundary is unchanged. -/
theorem tmIter_boundary_single_even (s : ℕ) (hs : s % 2 = 0) (b : Bool)
    (z : BinaryWord) : boundary (tmIter s [b]) (tmIter s z) = boundary [b] z := by
  simp [boundary, tmIter_last, hs, tmIter_head_word]

/-- Exact encoding length at even Thue–Morse depth. -/
theorem tmIter_encoded_length_even (s : ℕ) (hs : s % 2 = 0) (z : BinaryWord) :
    (encode (tmIter s z)).length = z.length * rootLength s + count10 z := by
  induction z with
  | nil =>
    have h : tmIter s [] = [] := List.head?_eq_none_iff.mp (tmIter_head_word s [])
    simp [h, count10]
  | cons b z ih =>
    change (encode (tmIter s ([b] ++ z))).length =
      (b :: z).length * rootLength s + count10 (b :: z)
    rw [tmIter_append, encode_append, tmIter_boundary_single_even s hs,
      List.length_append, List.length_append, tmIter_encoded_length_single_even s hs, ih]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, count10]
    omega

/-- Encoding a concatenation adds at most one digit between consecutive words. -/
theorem encode_length_append_le (u v : BinaryWord) :
    (encode (u ++ v)).length ≤ (encode u).length + (encode v).length + 1 := by
  rw [encode_append, List.length_append, List.length_append]
  have h := boundary_length_le_one u v
  omega

private theorem even_descent_cut {s : ℕ} {v z : BinaryWord}
    (hfactor : IsFactor (tmIter s z) v)
    (hdescent : v.length + 4 ≤ 2 ^ s * (z.length + 4)) :
    ∃ p q : BinaryWord, v = p ++ tmIter s z ++ q ∧
      p.length + q.length + 4 ≤ 4 * 2 ^ s := by
  obtain ⟨p, q, hcut⟩ := factor_iff_exists.mp hfactor
  have hlen := congrArg List.length hcut
  simp only [List.length_append, tmIter_length] at hlen
  rw [Nat.mul_add, Nat.mul_comm (2 ^ s) 4] at hdescent
  exact ⟨p, q, hcut, by omega⟩

/-- Short interiors impose an upper bound on the original ternary length. -/
theorem even_descent_upper_if_short {s L : ℕ} {v z : BinaryWord}
    (he : s % 2 = 0)
    (hfactor : IsFactor (tmIter s z) v)
    (hdescent : v.length + 4 ≤ 2 ^ s * (z.length + 4))
    (hupper : L ≤ (encode v).length + 2)
    (hshort : z.length ≤ 15) : L ≤ 26 * 2 ^ s := by
  have hr := tmIter_encoded_length_exact s
  simp only [he, ite_true, tmIter_encoded_length] at hr
  obtain ⟨p, q, hcut, houter⟩ := even_descent_cut hfactor hdescent
  have hcount := count10_bound z
  have hmul : z.length * rootLength s ≤ 15 * rootLength s :=
    Nat.mul_le_mul_right _ hshort
  have hinterior : (encode (tmIter s z)).length ≤ 20 * 2 ^ s + 2 := by
    rw [tmIter_encoded_length_even s he z]
    omega
  have hp := encode_length_bound p
  have hq := encode_length_bound q
  have hb1 := encode_length_append_le p (tmIter s z ++ q)
  have hb2 := encode_length_append_le (tmIter s z) q
  rw [hcut, List.append_assoc] at hupper
  omega

theorem optimal_even_descent_length_of_scaled {s L : ℕ} {v z : BinaryWord}
    (he : s % 2 = 0)
    (hfactor : IsFactor (tmIter s z) v)
    (hdescent : v.length + 4 ≤ 2 ^ s * (z.length + 4))
    (hupper : L ≤ (encode v).length + 2)
    (hcrit : 26 * 2 ^ s < L) : 16 ≤ z.length := by
  by_cases hshort : z.length ≤ 15
  · have h := even_descent_upper_if_short he hfactor hdescent hupper hshort
    omega
  · omega

/-- A length estimate for the two outer pieces of a desubstituted interior. -/
theorem optimal_even_descent_length {s L : ℕ} {v z : BinaryWord}
    (hs : 0 < s) (he : s % 2 = 0)
    (hfactor : IsFactor (tmIter s z) v)
    (hdescent : v.length + 4 ≤ 2 ^ s * (z.length + 4))
    (hupper : L ≤ (encode v).length + 2)
    (hlower : 21 * rootLength s ≤ L) : 16 ≤ z.length := by
  apply optimal_even_descent_length_of_scaled he hfactor hdescent hupper
  have ha : 4 ≤ (2 : ℕ) ^ s := by
    have hs2 : 2 ≤ s := by omega
    have hpow := Nat.two_pow_pos (s - 2)
    calc
      4 ≤ 2 ^ (s - 2) * 4 := by omega
      _ = 2 ^ s := by
        rw [← show (2 : ℕ) ^ 2 = 4 by decide, ← Nat.pow_add,
          show s - 2 + 2 = s by omega]
  have hr := tmIter_encoded_length_exact s
  simp only [he, ite_true, tmIter_encoded_length] at hr
  omega

theorem optimal_even_two_descent_length {L : ℕ} {v z : BinaryWord}
    (hfactor : IsFactor (tmIter 2 z) v)
    (hdescent : v.length + 4 ≤ 4 * (z.length + 4))
    (hupper : L ≤ (encode v).length + 2)
    (hL : 100 < L) : 15 ≤ z.length := by
  obtain ⟨p, q, hcut, houter⟩ := even_descent_cut hfactor hdescent
  change p.length + q.length + 4 ≤ 16 at houter
  have hp := encode_length_bound p
  have hq := encode_length_bound q
  have hb1 := encode_length_append_le p (tmIter 2 z ++ q)
  have hb2 := encode_length_append_le (tmIter 2 z) q
  have hz := count10_bound z
  have hz' := tmIter_encoded_length_even 2 (by decide) z
  rw [show rootLength 2 = 5 by decide] at hz'
  rw [hcut, List.append_assoc] at hupper
  omega

/-- At depth two, equal endpoints remove at least one of the outer insertions. -/
theorem optimal_even_exception_two {L : ℕ} {v z : BinaryWord} {b : Bool}
    (hfactor : IsFactor (tmIter 2 z) v)
    (hdescent : v.length + 4 ≤ 4 * (z.length + 4))
    (hupper : L ≤ (encode v).length + 2)
    (hz : z.length ≤ 15) (hc : count10 z ≤ 4)
    (hhead : z.head? = some b) (hlast : z.getLast? = some b) : L ≤ 100 := by
  obtain ⟨p, q, hcut, houter⟩ := even_descent_cut hfactor hdescent
  change p.length + q.length + 4 ≤ 16 at houter
  have hp := encode_length_bound p
  have hq := encode_length_bound q
  have hb1 := boundary_length_le_one p (tmIter 2 z ++ q)
  have hb2 := boundary_length_le_one (tmIter 2 z) q
  have hhead' : (tmIter 2 z ++ q).head? = some b := by
    rw [List.head?_append, tmIter_head_word, hhead]
    rfl
  have hlast' : (tmIter 2 z).getLast? = some b := by
    obtain ⟨zs, hz⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hz, tmIter_append, List.getLast?_append, tmIter_last]
    rfl
  have hz' := tmIter_encoded_length_even 2 (by decide) z
  rw [show rootLength 2 = 5 by decide] at hz'
  rw [hcut, List.append_assoc, encode_append p, encode_append (tmIter 2 z)] at hupper
  simp only [List.length_append] at hupper
  cases b
  · have hempty : boundary (tmIter 2 z) q = [] := by
      unfold boundary
      rw [hlast']
      simp
    simp only [hempty, List.length_nil] at hupper
    omega
  · have hempty : boundary p (tmIter 2 z ++ q) = [] := by
      unfold boundary
      rw [hhead']
      simp
    simp only [hempty, List.length_nil] at hupper
    omega

/-- The singleton square seam is empty for true, and also at even depths. -/
theorem tmIter_boundary_square_single (s : ℕ) (b : Bool)
    (hseam : b = true ∨ s % 2 = 0) :
    boundary (tmIter s [b]) (tmIter s [b]) = [] := by
  rcases hseam with rfl | he
  · simp [boundary, tmIter_head]
  · cases b <;> simp [boundary, tmIter_last, tmIter_head, he]

/-- Lift a square of singleton images by a further morphism iterate and encode it. -/
theorem tmIter_lift_single_square {z : BinaryWord} (s k : ℕ) (b : Bool)
    (hseam : b = true ∨ (s + k) % 2 = 0)
    (h : IsFactor (tmIter k [b] ++ tmIter k [b]) z) :
    ∃ U : Word, HasSquareRoot (encode (tmIter s z)) U ∧
      U.length = rootLength (s + k) := by
  let r := tmIter (s + k) [b]
  have hlen : (encode r).length = rootLength (s + k) := by
    rcases hseam with hb | he
    · subst b
      exact tmIter_encoded_length _
    · exact tmIter_encoded_length_single_even _ he b
  have hbin : IsFactor (r ++ r) (tmIter s z) := by
    have hf := tmIter_factor s h
    rw [tmIter_append, ← tmIter_add] at hf
    exact hf
  refine ⟨encode r, ⟨?_, ?_⟩, hlen⟩
  · intro hnil
    have hzero := congrArg List.length hnil
    rw [hlen] at hzero
    exact (Nat.ne_of_gt (rootLength_pos _)) hzero
  · have hencoded := encode_factor hbin
    rw [encode_append, tmIter_boundary_square_single _ _ hseam, List.append_nil] at hencoded
    exact hencoded

end TernarySixPalindromes
