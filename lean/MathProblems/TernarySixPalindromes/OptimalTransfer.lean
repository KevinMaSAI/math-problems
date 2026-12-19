import MathProblems.TernarySixPalindromes.ForbiddenPatterns

namespace TernarySixPalindromes

/-- At depth two, each letter contributes at least one insertion within its
four-letter image. Extra insertions between images only improve the bound. -/
private theorem extra_encode_tm_two_lower (w : BinaryWord) :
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

private theorem extra_encode_lower (r : ℕ) (hr : 2 ≤ r) (w : BinaryWord) :
    5 * (tmIter r w).length ≤ 4 * (encode (tmIter r w)).length := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [tmIter_add]
  exact extra_encode_tm_two_lower _

/-- The two seams of an encoded repeated block use the same insertion. -/
theorem encode_iter_repeat_prefix (r : ℕ) {p x : BinaryWord}
    (hx : x ≠ []) (hpre : x <+: p) :
    let z := tmIter r p
    let a := encode (tmIter r x)
    let q := encode z ++ boundary z z
    encode (tmIter r (p ++ p ++ x)) = q ++ q ++ a ∧ a <+: q := by
  dsimp
  obtain ⟨t, rfl⟩ := hpre
  let y := tmIter r x
  let z := tmIter r (x ++ t)
  have hy : y ≠ [] := by
    intro hn
    have hlen : y.length = 0 := by simp [hn]
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hlx : 0 < x.length := List.length_pos_iff.mpr hx
    have hh : y.length = 2 ^ r * x.length := tmIter_length r x
    exact (Nat.ne_of_gt (Nat.mul_pos hpos hlx)) (hh.symm.trans hlen)
  have hz : z = y ++ tmIter r t := tmIter_append r x t
  have hh : ∃ b, y.head? = some b := by
    obtain ⟨b, u, h⟩ := List.ne_nil_iff_exists_cons.mp hy
    exact ⟨b, by simp [h]⟩
  obtain ⟨b, hb⟩ := hh
  have hzb : z.head? = some b := by
    rw [hz, List.head?_append, hb]
    rfl
  have hs : boundary z y = boundary z z := by
    unfold boundary
    rw [hb, hzb]
  have hs' : boundary z (z ++ y) = boundary z z := by
    unfold boundary
    rw [List.head?_append, hzb]
    rfl
  constructor
  · rw [tmIter_append, tmIter_append]
    change encode ((z ++ z) ++ y) =
      (encode z ++ boundary z z) ++ (encode z ++ boundary z z) ++ encode y
    rw [List.append_assoc, encode_append, encode_append z y, hs, hs']
    simp only [List.append_assoc]
  · change encode y <+: (encode z ++ boundary z z)
    rw [hz, encode_append]
    exact ⟨boundary y (tmIter r t) ++ encode (tmIter r t) ++
      boundary (y ++ tmIter r t) (y ++ tmIter r t), by simp [List.append_assoc]⟩

/-- Encoded images of the period-three and period-six obstructions violate the
cutoff at every depth at least two. Parity is unnecessary for these bounds. -/
theorem encode_extra_iter_has_large_period (r : ℕ) (hr : 2 ≤ r)
    {p x : BinaryWord} (hpre : x <+: p)
    (hlen : (p.length = 3 ∧ x.length = 1) ∨ (p.length = 6 ∧ x.length = 2)) :
    ∃ k : ℕ, 0 < k ∧ (encode (tmIter r (p ++ p ++ x))).HasPeriod k ∧
      9 * k ≤ 4 * (encode (tmIter r (p ++ p ++ x))).length := by
  have hx : x ≠ [] := by
    intro hm
    rcases hlen with hp | hp <;> simp [hm] at hp
  let z := tmIter r p
  let a := encode (tmIter r x)
  let q := encode z ++ boundary z z
  obtain ⟨heq, haq⟩ : encode (tmIter r (p ++ p ++ x)) = q ++ q ++ a ∧ a <+: q :=
    encode_iter_repeat_prefix r hx hpre
  have hbnd : (boundary z z).length ≤ 1 := by
    unfold boundary
    split <;> decide
  have hu := encode_length_bound z
  have hq : q.length = (encode z).length + (boundary z z).length :=
    by simp [q]
  have hzl : z.length = 2 ^ r * p.length := tmIter_length r p
  have hxl := extra_encode_lower r hr x
  change 5 * (tmIter r x).length ≤ 4 * a.length at hxl
  rw [tmIter_length] at hxl
  have hm : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) hr
  have hqpos : 0 < q.length := by
    have h := haq.length_le
    rcases hlen with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] at hxl <;> omega
  have hqa : q.length ≤ 4 * a.length := by
    rcases hlen with ⟨hp, hx⟩ | ⟨hp, hx⟩ <;>
      rw [hp] at hzl <;> rw [hx] at hxl <;> omega
  refine ⟨q.length, hqpos, ?_, ?_⟩
  · rw [heq]
    exact period_append_append_of_prefix haq
  · rw [heq]
    simp only [List.length_append]
    omega

/-- Avoidance transfers from the ambient encoded word to the descended word. -/
theorem avoidsExtra_of_iterate_factor {v z : BinaryWord} (r : ℕ) (hr : 2 ≤ r)
    (hfree : NineFourthFree (encode v)) (hz : IsFactor (tmIter r z) v)
    {p x : BinaryWord} (hpre : x <+: p)
    (hlen : (p.length = 3 ∧ x.length = 1) ∨ (p.length = 6 ∧ x.length = 2)) :
    ¬ IsFactor (p ++ p ++ x) z := by
  intro hf
  obtain ⟨k, hk, hper, hlen⟩ := encode_extra_iter_has_large_period r hr hpre hlen
  exact hfree.not_factor_of_period hk hper hlen (encode_factor ((tmIter_factor r hf).trans hz))

/-- A periodic word with length between two and three periods consists of
two full blocks and a prefix of its period block. -/
theorem period_two_blocks_and_prefix {α : Type*} {w : List α} {k : ℕ}
    (hp : w.HasPeriod k) (hl : 2 * k ≤ w.length) (hu : w.length ≤ 3 * k) :
    ∃ p x : List α, p.length = k ∧ x.length = w.length - 2 * k ∧
      x <+: p ∧ w = p ++ p ++ x := by
  let p := w.take k
  let d := w.drop k
  let x := d.drop k
  have hpl : p.length = k := by simp [p, Nat.min_eq_left (show k ≤ w.length by omega)]
  have hdl : d.length = w.length - k := List.length_drop
  have hxl : x.length = w.length - 2 * k := by
    dsimp [x]
    rw [List.length_drop, hdl]
    omega
  have hw : p ++ d = w := List.take_append_drop k w
  have hd : d <+: w := hp.drop_prefix k
  have hpp : p <+: w := List.take_prefix k w
  have hpd : p <+: d := List.prefix_of_prefix_length_le hpp hd (by omega)
  have hdx : p ++ x = d := by
    have h := List.prefix_iff_eq_append.mp hpd
    rw [hpl] at h
    exact h
  have hxd : x <+: d := by
    apply (List.prefix_append_right_inj p).mp
    rw [hdx, hw]
    exact hd
  have hxp : x <+: p := List.prefix_of_prefix_length_le (hxd.trans hd) hpp (by omega)
  exact ⟨p, x, hpl, hxl, hxp, by rw [List.append_assoc, hdx, hw]⟩

/-- The transferred exclusions expressed using arbitrary factors and periods. -/
theorem avoidsExtraPeriod_of_iterate_factor {v z : BinaryWord} (r : ℕ) (hr : 2 ≤ r)
    (hfree : NineFourthFree (encode v)) (hz : IsFactor (tmIter r z) v)
    {w : BinaryWord} {k : ℕ}
    (hlen : (w.length = 7 ∧ k = 3) ∨ (w.length = 14 ∧ k = 6))
    (hper : w.HasPeriod k) : ¬ IsFactor w z := by
  have hl : 2 * k ≤ w.length := by rcases hlen with h | h <;> omega
  have hu : w.length ≤ 3 * k := by rcases hlen with h | h <;> omega
  obtain ⟨p, x, hp, hx, hpre, hw⟩ := period_two_blocks_and_prefix hper hl hu
  rw [hw]
  apply avoidsExtra_of_iterate_factor r hr hfree hz hpre
  rcases hlen with ⟨hwlen, hk⟩ | ⟨hwlen, hk⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end TernarySixPalindromes
