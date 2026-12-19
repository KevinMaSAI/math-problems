import MathProblems.TernarySixPalindromes.Morphism
import MathProblems.TernarySixPalindromes.Encoding
import Mathlib.Order.Monotone.Basic

namespace TernarySixPalindromes

theorem count10_append (u v : BinaryWord) :
    count10 (u ++ v) = count10 u + (boundary u v).length + count10 v := by
  have h := congrArg List.length (encode_append u v)
  simp only [List.length_append, encode_length] at h
  omega

/-- Two coupled equations count the descents of both singleton images. -/
theorem tmIter_count10_step (s : ℕ) :
    count10 (tmIter (s+1) [true]) =
      count10 (tmIter s [true]) + count10 (tmIter s [false]) +
        (if s % 2 = 0 then 1 else 0)
    ∧ count10 (tmIter (s+1) [false]) =
      count10 (tmIter s [true]) + count10 (tmIter s [false]) := by
  constructor
  · rw [tmIter_succ_single]
    have h := count10_append (tmIter s [true]) (tmIter s [false])
    simp [boundary, tmIter_last, tmIter_head] at h
    change count10 (tmIter s [true] ++ tmIter s [false]) = _
    by_cases hs : s % 2 = 0 <;> simp [hs] at h ⊢ <;> omega
  · rw [tmIter_succ_single]
    have h := count10_append (tmIter s [false]) (tmIter s [true])
    simp [boundary, tmIter_head] at h
    change count10 (tmIter s [false] ++ tmIter s [true]) = _
    omega

theorem tmIter_count10_exact (s : ℕ) :
    (count10 (tmIter s [true]) =
      count10 (tmIter s [false]) + s % 2) ∧
    (if s % 2 = 0 then 3 * count10 (tmIter s [true]) + 1 = 2 ^ s
      else 3 * count10 (tmIter s [true]) = 2 ^ s + 1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    obtain ⟨h₁, h₂⟩ := tmIter_count10_step s
    obtain ⟨ih₁, ih₂⟩ := ih
    by_cases hs : s % 2 = 0
    · have ht : (s + 1) % 2 ≠ 0 := by omega
      simp only [hs, ite_true] at h₁ ih₂
      simp only [ht, ite_false, Nat.pow_succ]
      constructor <;> omega
    · have ht : (s + 1) % 2 = 0 := by omega
      simp only [hs, ite_false] at h₁ ih₂
      simp only [ht, ite_true, Nat.pow_succ]
      constructor <;> omega

theorem tmIter_encoded_length_exact (s : ℕ) :
    if s % 2 = 0 then 3 * (encode (tmIter s [true])).length + 1 = 4 * 2 ^ s
    else 3 * (encode (tmIter s [true])).length = 4 * 2 ^ s + 1 := by
  have h := (tmIter_count10_exact s).2
  rw [encode_length, tmIter_length]
  simp only [List.length_singleton, Nat.mul_one]
  by_cases hs : s % 2 = 0 <;> simp only [hs, ite_true, ite_false] at h ⊢ <;> omega

theorem tmIter_encoded_length (s : ℕ) :
    (encode (tmIter s [true])).length = rootLength s := by
  have h := tmIter_encoded_length_exact s
  unfold rootLength
  by_cases hs : s % 2 = 0 <;> simp only [hs, ite_true, ite_false] at h ⊢ <;> omega

/-- The parity-dependent numerator is exactly divisible by three. -/
theorem rootLength_exact_numerator (s : ℕ) :
    3 * rootLength s = if s % 2 = 0 then 4 * 2 ^ s - 1 else 4 * 2 ^ s + 1 := by
  have h := tmIter_encoded_length_exact s
  rw [tmIter_encoded_length] at h
  by_cases hs : s % 2 = 0 <;> simp only [hs, ite_true, ite_false] at h ⊢ <;> omega

theorem rootLength_numerator_dvd (s : ℕ) :
    3 ∣ if s % 2 = 0 then 4 * 2 ^ s - 1 else 4 * 2 ^ s + 1 :=
  ⟨rootLength s, (rootLength_exact_numerator s).symm⟩

private theorem negOnePow (s : ℕ) :
    (-1 : Int) ^ s = if s % 2 = 0 then 1 else -1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Int.pow_succ, ih]
    by_cases hs : s % 2 = 0
    · have ht : (s + 1) % 2 ≠ 0 := by omega
      simp [hs, ht]
    · have ht : (s + 1) % 2 = 0 := by omega
      simp [hs, ht]

/-- Closed form without a natural-number subtraction or any rounding. -/
theorem rootLength_signed (s : ℕ) :
    3 * (rootLength s : Int) = 4 * (2 : Int) ^ s - (-1 : Int) ^ s := by
  have h := tmIter_encoded_length_exact s
  rw [tmIter_encoded_length] at h
  rw [negOnePow]
  by_cases hs : s % 2 = 0
  · simp only [hs, ite_true] at h ⊢
    have hc := congrArg Int.ofNat h
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hc
    change 3 * (rootLength s : Int) + 1 = 4 * (2 : Int) ^ s at hc
    omega
  · simp only [hs, ite_false] at h ⊢
    have hc := congrArg Int.ofNat h
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hc
    change 3 * (rootLength s : Int) = 4 * (2 : Int) ^ s + 1 at hc
    omega

theorem tmIter_count10_closed (s : ℕ) :
    count10 (tmIter s [true]) =
      if s % 2 = 0 then (2 ^ s - 1) / 3 else (2 ^ s + 1) / 3 := by
  have h := (tmIter_count10_exact s).2
  by_cases hs : s % 2 = 0 <;> simp only [hs, ite_true, ite_false] at h ⊢ <;> omega

theorem rootLength_ge_pow (s : ℕ) : 2 ^ s ≤ rootLength s := by
  rw [← tmIter_encoded_length, encode_length, tmIter_length]
  simp

theorem rootLength_pos (s : ℕ) : 0 < rootLength s :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos s) (rootLength_ge_pow s)

theorem rootLength_successive (s : ℕ) : rootLength s < rootLength (s+1) := by
  have h := tmIter_encoded_length_exact s
  have h' := tmIter_encoded_length_exact (s+1)
  rw [tmIter_encoded_length] at h h'
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  by_cases hs : s % 2 = 0
  · have ht : (s + 1) % 2 ≠ 0 := by omega
    simp only [hs, ht, ite_true, ite_false, Nat.pow_succ] at h h'
    omega
  · have ht : (s + 1) % 2 = 0 := by omega
    simp only [hs, ht, ite_true, ite_false, Nat.pow_succ] at h h'
    omega

theorem rootLength_strictMono : StrictMono rootLength :=
  strictMono_nat_of_lt_succ rootLength_successive

/-- A convenient bound for proportional estimates at nonzero scales. -/
theorem rootLength_ge_96_93 (s : ℕ) (hs : 0 < s) :
    96 * 2 ^ s ≤ 93 * rootLength s := by
  have h := rootLength_exact_numerator s
  have hpow : 2 ≤ 2 ^ s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos k
    omega
  split at h <;> omega

theorem tmIter_encoded_square {v : BinaryWord} (s : ℕ) (b : Bool)
    (h : IsFactor (tmIter (s+3) [b]) v) :
    ∃ U : Word, HasSquareRoot (encode v) U ∧ U.length = rootLength s := by
  refine ⟨encode (tmIter s [true]), ⟨?_, ?_⟩, tmIter_encoded_length s⟩
  · intro hz
    have hzero := congrArg List.length hz
    rw [tmIter_encoded_length] at hzero
    exact (Nat.ne_of_gt (rootLength_pos s)) hzero
  · exact encode_square (tmIter_head s true) ((tmIter_square s b).trans h)

end TernarySixPalindromes
