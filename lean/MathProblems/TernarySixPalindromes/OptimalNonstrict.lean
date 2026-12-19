import MathProblems.TernarySixPalindromes.OptimalGeneral

namespace TernarySixPalindromes

private theorem exists_twenty_bracket (L : ℕ) (hL : 61 ≤ L) :
    ∃ s, 1 ≤ s ∧ 20 * rootLength s < L ∧ L ≤ 20 * rootLength (s + 1) := by
  have hstart : 20 * rootLength 1 < L := by
    have h : rootLength 1 = 3 := by decide
    omega
  have hstep (n : ℕ) : n + 1 ≤ rootLength n := by
    induction n with
    | zero => decide
    | succ n ih => have h := rootLength_successive n; omega
  have bracketBelow (n : ℕ) : L ≤ 20 * rootLength n →
      ∃ s, 1 ≤ s ∧ 20 * rootLength s < L ∧ L ≤ 20 * rootLength (s + 1) := by
    induction n with
    | zero =>
      have h : rootLength 0 = 1 := by decide
      omega
    | succ n ih =>
      intro hhi
      by_cases hlo : 20 * rootLength n < L
      · have hn : 1 ≤ n := by
          by_cases hn : 1 ≤ n
          · exact hn
          have hn0 : n = 0 := by omega
          subst n
          change L ≤ 20 * rootLength 1 at hhi
          omega
        exact ⟨n, hn, hlo, hhi⟩
      · exact ih (by omega)
  exact bracketBelow L (by have h := hstep L; omega)

private theorem odd_descent_length_twenty {W : Word} {v z : BinaryWord} {s : ℕ}
    (hs : s % 2 ≠ 0) (hL : 20 * rootLength s < W.length)
    (hcut : W.length ≤ (encode v).length + 2)
    (hlen : v.length + 4 ≤ 2 ^ s * (z.length + 4)) :
    13 ≤ z.length := by
  have hb := encode_length_bound v
  have hR := rootLength_exact_numerator s
  simp only [hs, ite_false] at hR
  by_cases hsmall : 13 ≤ z.length
  · exact hsmall
  have hupper := Nat.mul_le_mul_left (2 ^ s) (show z.length + 4 ≤ 16 by omega)
  rw [Nat.mul_comm (2 ^ s) 16] at hupper
  omega

/-- The nonstrict coefficient 20 holds at every length at least 61. -/
theorem prescribed_square_nonstrict_20_large (W : Word) (hL : 61 ≤ W.length)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ s : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length ≤ 20 * U.length := by
  obtain ⟨s, hs, hlo, hhi⟩ := exists_twenty_bracket W.length hL
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hf hp
  have hfv : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hf.factor hv)
  obtain ⟨z, hz, hlen⟩ := exists_descent v hfv s
  have havoid : AvoidsForbidden z := avoidsForbidden_of_iterate_factor s hfv hz
  have liftSquare (k : ℕ) (hk : 1 ≤ k) (b : Bool)
      (hseam : b = true ∨ (s + k) % 2 = 0)
      (hsq : IsFactor (tmIter k [b] ++ tmIter k [b]) z) :
      ∃ r : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength r ∧
        W.length ≤ 20 * U.length := by
    obtain ⟨u, hu, hul⟩ := tmIter_lift_single_square s k b hseam hsq
    have hu' := transport_root e (hu.factor (encode_factor hz)) hv
    have hl' : (u.map e).length = rootLength (s + k) := by simpa using hul
    have hm := rootLength_strictMono.monotone (show s + 1 ≤ s + k by omega)
    exact ⟨s + k, u.map e, hu', hl', by omega⟩
  by_cases he : s % 2 = 0
  · have hs2 : 2 ≤ s := by omega
    have h7 : ∀ w : BinaryWord, IsFactor w z → w.length = 7 → ¬ w.HasPeriod 3 := by
      intro w hw hwlen hperiod
      exact avoidsExtraPeriod_of_iterate_factor s hs2 hfv hz (Or.inl ⟨hwlen, rfl⟩) hperiod hw
    have h14 : ∀ w : BinaryWord, IsFactor w z → w.length = 14 → ¬ w.HasPeriod 6 := by
      intro w hw hwlen hperiod
      exact avoidsExtraPeriod_of_iterate_factor s hs2 hfv hz (Or.inr ⟨hwlen, rfl⟩) hperiod hw
    have htargets : IsFactor [true,false,true,false] z ∨
        IsFactor [true,false,false,true,true,false,false,true] z ∨
        IsFactor [false,true,true,false,false,true,true,false] z := by
      by_cases he2 : s = 2
      · subst s
        have h100 : 100 < W.length := by
          have h : rootLength 2 = 5 := by decide
          omega
        have hz15 := optimal_even_two_descent_length hz hlen hcut h100
        by_cases hz16 : 16 ≤ z.length
        · exact even_binary_square hz16 havoid h7 h14
        have hEq : z.length = 15 := by omega
        rcases even_binary_square_or_exception hEq havoid h7 h14 with h | h | h
        · exact h
        · subst z
          have hh := optimal_even_exception_two hz hlen hcut
            (by decide) (by decide) (b := false) (by decide) (by decide)
          exact False.elim (by omega)
        · subst z
          have hh := optimal_even_exception_two hz hlen hcut
            (by decide) (by decide) (b := true) (by decide) (by decide)
          exact False.elim (by omega)
      · have hs4 : 4 ≤ s := by omega
        have ha : 16 ≤ 2 ^ s := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hs4
        have hR := tmIter_encoded_length_exact s
        simp only [he, ite_true, tmIter_encoded_length] at hR
        have hcrit : 26 * 2 ^ s < W.length := by omega
        have hz16 := optimal_even_descent_length_of_scaled he hz hlen hcut hcrit
        exact even_binary_square hz16 havoid h7 h14
    rcases htargets with h | h | h
    · exact liftSquare 1 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) false (Or.inr (by omega)) h
  · have hz13 := odd_descent_length_twenty he hlo hcut hlen
    rcases odd_binary_square hz13 havoid with h | h | h
    · exact liftSquare 1 (by decide) false (Or.inr (by omega)) h
    · exact liftSquare 1 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) true (Or.inl rfl) h

/-- A nonstrict proportional bound with coefficient 20, from length ten. -/
theorem prescribed_square_nonstrict_20_from_10 (W : Word) (hL : 10 ≤ W.length)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ s : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length ≤ 20 * U.length := by
  by_cases hsmall : W.length ≤ 20
  · obtain ⟨s, u, hu, hul⟩ := exists_prescribed_square_from_10 W hL hf hp
    have hpos := rootLength_pos s
    exact ⟨s, u, hu, hul, by omega⟩
  by_cases hmedium : W.length ≤ 60
  · obtain ⟨u, hu, hlen | hlen⟩ := square_root_three_or_five (by omega) hf hp
    · refine ⟨1, u, hu, hlen.trans ?_, by omega⟩
      decide
    · refine ⟨2, u, hu, hlen.trans ?_, by omega⟩
      decide
  · exact prescribed_square_nonstrict_20_large W (by omega) hf hp

end TernarySixPalindromes
