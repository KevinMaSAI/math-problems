import MathProblems.CantorPalindrome.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The obstruction at the shift `1 / 3 ^ 13`. -/

namespace CantorPalindrome

/-- Interpret the binary digits of `b` as ternary digits zero and two. -/
def sharpLift : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => 3 * sharpLift n (b / 2) + 2 * (b % 2)

/-- The zero-based digits of the residue of `m` modulo `3 ^ 13`. -/
def sharpDigit (m j : ℕ) : Digit :=
  Fin.ofNat 3 (m / 3 ^ (12 - j))

/-- A finite search which includes leading zeros and both candidate lengths. -/
def sharpCheck (m : ℕ) : Bool :=
  (List.range 2).any fun l =>
    let L := l + 4
    (List.range (14-L)).any fun s =>
      (List.range L).all fun j => sharpDigit m (s+j) == sharpDigit m (s+(L-1-j))

theorem sharpCheck_sound {m : ℕ} (h : sharpCheck m = true) :
    ∃ s L, (L = 4 ∨ L = 5) ∧ s+L ≤ 13 ∧ PalindromeAt (sharpDigit m) s L := by
  simp only [sharpCheck, List.any_eq_true, List.mem_range, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨l, hl, s, hs, hj⟩ := h
  refine ⟨s, l+4, by omega, by omega, ?_⟩
  exact hj

set_option maxHeartbeats 0 in
private theorem sharpBlock (k : Fin 128) :
    ∀ (i : Fin 64) (c : Fin 2), sharpCheck (sharpLift 13 (64*k.val+i.val)+1+c.val) = true := by
  fin_cases k <;> decide +kernel

/-- The kernel-checked finite obstruction for all 13 input digits and both carries. -/
theorem sharp_certificate (b : Fin 8192) (c : Fin 2) :
    sharpCheck (sharpLift 13 b.val+1+c.val) = true := by
  let k : Fin 128 := ⟨b.val/64, by have := b.isLt; omega⟩
  let i : Fin 64 := ⟨b.val%64, by omega⟩
  have he : 64*k.val+i.val = b.val := by simp [k, i, Nat.div_add_mod]
  simpa only [he] using sharpBlock k i c

private def sharpBin (a : TernaryWord) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * sharpBin a n + (a n).val / 2

private def sharpPrefix (a : TernaryWord) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3 * sharpPrefix a n + (a n).val

private theorem sharpBin_lt (a : TernaryWord) (n : ℕ) :
    sharpBin a n < 2 ^ n := by
  induction n with
  | zero => simp [sharpBin]
  | succ n ih =>
    have ha := (a n).isLt
    rw [pow_succ]
    simp only [sharpBin]
    omega

private theorem sharpLift_bin (a : TernaryWord) (ha : ∀ n, a n ≠ 1) (n : ℕ) :
    sharpLift n (sharpBin a n) = sharpPrefix a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (a n).val ≠ 1 := fun h => ha n (Fin.ext h)
    have h2 := (a n).isLt
    have hd : (2 * sharpBin a n + (a n).val/2) / 2 = sharpBin a n := by omega
    have hm : 2 * ((2 * sharpBin a n + (a n).val/2) % 2) = (a n).val := by omega
    simp only [sharpBin, sharpLift, sharpPrefix, hd, ih, hm]

open scoped BigOperators

private theorem sharpPrefix_cast (a : TernaryWord) (n : ℕ) :
    (sharpPrefix a n : ℝ) = (3 : ℝ)^n *
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
  induction n with
  | zero => simp [sharpPrefix]
  | succ n ih =>
    rw [sharpPrefix, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, ih]
    change 3 * (3^n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) + (a n).val =
      (3 : ℝ)^(n+1) *
        ((∑ i ∈ Finset.range n, Real.ofDigitsTerm a i) + (a n).val * (3^(n+1))⁻¹)
    rw [mul_add, mul_left_comm ((3:ℝ)^(n+1)) _ _, mul_inv_cancel₀ (by positivity), mul_one]
    rw [pow_succ]
    ring

private theorem sharpFloor (a : TernaryWord) :
    ∃ c : Fin 2, ⌊(Real.ofDigits a + 1 / (3 : ℝ)^13) * (3 : ℝ)^13⌋₊ =
      sharpPrefix a 13 + 1 + c.val := by
  let t := Real.ofDigits (fun i => a (i+13))
  have ht0 : 0 ≤ t := Real.ofDigits_nonneg _
  have ht1 : t ≤ 1 := Real.ofDigits_le_one _
  have hpow : (3 : ℝ)^13 ≠ 0 := by positivity
  have hs : (Real.ofDigits a + 1 / (3 : ℝ)^13) * (3 : ℝ)^13 =
      (sharpPrefix a 13 : ℝ) + 1 + t := by
    rw [Real.ofDigits_eq_sum_add_ofDigits a 13, sharpPrefix_cast]
    change ((_ + ((3:ℝ)^13)⁻¹ * t) + 1/3^13) * 3^13 = _ + 1 + t
    field_simp [hpow] <;> ring
  by_cases ht : t = 1
  · refine ⟨1, ?_⟩
    rw [hs, ht, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.floor_natCast] <;> rfl
  · refine ⟨0, ?_⟩
    have hlt := lt_of_le_of_ne ht1 ht
    apply (Nat.floor_eq_iff (by rw [hs]; positivity)).2
    simp only [Fin.val_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [hs]
    constructor <;> linarith

private theorem sharpCanonical {z : ℝ} (hz : 0 ≤ z) {m : ℕ}
    (hm : ⌊z * (3 : ℝ)^13⌋₊ = m) {j : ℕ} (hj : j < 13) :
    ternaryDigits z j = sharpDigit m j := by
  let d : ℕ := 3^(12-j)
  have hd0 : d ≠ 0 := by dsimp [d]; positivity
  have hd : z * (3 : ℝ)^13 = (z * (3 : ℝ)^(j+1)) * (d : ℝ) := by
    have he : j+1+(12-j) = 13 := by omega
    calc
      z * (3:ℝ)^13 = z * (3:ℝ)^(j+1+(12-j)) := by rw [he]
      _ = (z * (3:ℝ)^(j+1)) * (d : ℝ) := by
        simp only [d, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  have hf := Nat.mul_cast_floor_div_cancel hd0 (z * (3:ℝ)^(j+1))
  rw [← hd, hm] at hf
  have hs : z * (3:ℝ)^(j+1) =
      Int.fract z * (3:ℝ)^(j+1) + (⌊z⌋₊ * (3:ℕ)^(j+1) : ℕ) := by
    simp only [Int.fract, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      natCast_floor_eq_intCast_floor hz]
    ring
  rw [hs, Nat.floor_add_natCast (by positivity)] at hf
  apply Fin.ext
  change ⌊Int.fract z * (3 : ℝ) ^ (j+1)⌋₊ % 3 = (m / d) % 3
  rw [hf, pow_succ (3 : ℕ) j, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

/-- Every Cantor point encounters a palindrome of length four or five in the
first thirteen canonical fractional digits after this specific shift. -/
theorem sharp_obstruction (x : ℝ) (hx : x ∈ cantorSet) :
    ∃ s L : ℕ, (L = 4 ∨ L = 5) ∧ s+L ≤ 13 ∧
      PalindromeAt (ternaryDigits (x + 1 / (3 : ℝ)^13)) s L := by
  rw [cantorSet_eq_zero_two_ofDigits] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc⟩ := sharpFloor a
  let b : Fin 8192 := ⟨sharpBin a 13, sharpBin_lt a 13⟩
  have hbin : sharpLift 13 b.val = sharpPrefix a 13 := sharpLift_bin a ha _
  have hcheck := sharp_certificate b c
  rw [hbin] at hcheck
  obtain ⟨s, L, hL, hs, hp⟩ := sharpCheck_sound hcheck
  refine ⟨s, L, hL, hs, ?_⟩
  intro j hj
  have hz : 0 ≤ Real.ofDigits a + 1 / (3:ℝ)^13 :=
    add_nonneg (Real.ofDigits_nonneg _) (by positivity)
  rw [sharpCanonical hz hc (j := s+j) (by omega),
    sharpCanonical hz hc (j := s+(L-1-j)) (by omega)]
  exact hp j hj

end CantorPalindrome
