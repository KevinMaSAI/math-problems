import MathProblems.TernarySixPalindromes.OptimalFinite
import MathProblems.TernarySixPalindromes.OptimalLengths
import MathProblems.TernarySixPalindromes.OptimalTransfer
import MathProblems.TernarySixPalindromes.OptimalThreshold
import MathProblems.TernarySixPalindromes.Reduction

namespace TernarySixPalindromes

private theorem exists_root_bracket (L : ℕ) (hL : 63 ≤ L) :
    ∃ s, 1 ≤ s ∧ 21 * rootLength s ≤ L ∧ L < 21 * rootLength (s + 1) := by
  have hstart : 21 * rootLength 1 ≤ L := by
    have h : rootLength 1 = 3 := by decide
    omega
  have hstep (n : ℕ) : n + 1 ≤ rootLength n := by
    induction n with
    | zero => decide
    | succ n ih => have h := rootLength_successive n; omega
  have bracketBelow (n : ℕ) : L < 21 * rootLength n →
      ∃ s, 1 ≤ s ∧ 21 * rootLength s ≤ L ∧ L < 21 * rootLength (s + 1) := by
    induction n with
    | zero =>
      have h : rootLength 0 = 1 := by decide
      omega
    | succ n ih =>
      intro hhi
      by_cases hlo : 21 * rootLength n ≤ L
      · have hn : 1 ≤ n := by
          by_cases hn : 1 ≤ n
          · exact hn
          have hn0 : n = 0 := by omega
          subst n
          change L < 21 * rootLength 1 at hhi
          omega
        exact ⟨n, hn, hlo, hhi⟩
      · exact ih (by omega)
  exact bracketBelow L (by have h := hstep L; omega)

private theorem odd_descent_length {W : Word} {v z : BinaryWord} {s : ℕ}
    (hs : s % 2 ≠ 0) (hL : 21 * rootLength s ≤ W.length)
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


/-- At and beyond 63 letters, a descent to the maximal affordable scale yields a
square at a strictly larger prescribed scale. -/
theorem proportional_square_21_large (W : Word) (hL : 63 ≤ W.length)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ s : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s ∧
      W.length < 21 * U.length := by
  obtain ⟨s, hs, hlo, hhi⟩ := exists_root_bracket W.length hL
  obtain ⟨e, v, hv, hcut⟩ := exists_encoded_factor W (by omega) hf hp
  have hfv : NineFourthFree (encode v) := (nineFourthFree_map_iff e _).mp (hf.factor hv)
  obtain ⟨z, hz, hlen⟩ := exists_descent v hfv s
  have havoid : AvoidsForbidden z := avoidsForbidden_of_iterate_factor s hfv hz
  have liftSquare (k : ℕ) (hk : 1 ≤ k) (b : Bool)
      (hseam : b = true ∨ (s + k) % 2 = 0)
      (hsq : IsFactor (tmIter k [b] ++ tmIter k [b]) z) :
      ∃ r : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength r ∧
        W.length < 21 * U.length := by
    obtain ⟨u, hu, hul⟩ := tmIter_lift_single_square s k b hseam hsq
    have hu' := transport_root e (hu.factor (encode_factor hz)) hv
    have hl' : (u.map e).length = rootLength (s + k) := by simpa using hul
    have hm := rootLength_strictMono.monotone (show s + 1 ≤ s + k by omega)
    exact ⟨s + k, u.map e, hu', hl', by omega⟩
  by_cases he : s % 2 = 0
  · have hs2 : 2 ≤ s := by omega
    have hz16 := optimal_even_descent_length (show 0 < s by omega) he hz hlen hcut hlo
    have h7 : ∀ w : BinaryWord, IsFactor w z → w.length = 7 → ¬ w.HasPeriod 3 := by
      intro w hw hwlen hperiod
      exact avoidsExtraPeriod_of_iterate_factor s hs2 hfv hz (Or.inl ⟨hwlen, rfl⟩) hperiod hw
    have h14 : ∀ w : BinaryWord, IsFactor w z → w.length = 14 → ¬ w.HasPeriod 6 := by
      intro w hw hwlen hperiod
      exact avoidsExtraPeriod_of_iterate_factor s hs2 hfv hz (Or.inr ⟨hwlen, rfl⟩) hperiod hw
    rcases even_binary_square hz16 havoid h7 h14 with h | h | h
    · exact liftSquare 1 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) false (Or.inr (by omega)) h
  · have hz13 := odd_descent_length he hlo hcut hlen
    rcases odd_binary_square hz13 havoid with h | h | h
    · exact liftSquare 1 (by decide) false (Or.inr (by omega)) h
    · exact liftSquare 1 (by decide) true (Or.inl rfl) h
    · exact liftSquare 2 (by decide) true (Or.inl rfl) h

/-- A strict proportional bound with the integer constant 21, from length ten. -/
theorem proportional_square_21_from_10 : Guarantee 21 10 := by
  intro W hL hf hp
  by_cases hsmall : W.length < 21
  · obtain ⟨s, u, hu, hul⟩ := exists_prescribed_square_from_10 W hL hf hp
    have hpos := rootLength_pos s
    exact ⟨s, u, hu, hul, by omega⟩
  by_cases hmedium : W.length < 63
  · obtain ⟨u, hu, hlen | hlen⟩ := square_root_three_or_five (by omega) hf hp
    · refine ⟨1, u, hu, hlen.trans ?_, by omega⟩
      decide
    · refine ⟨2, u, hu, hlen.trans ?_, by omega⟩
      decide
  · exact proportional_square_21_large W (by omega) hf hp

end TernarySixPalindromes
