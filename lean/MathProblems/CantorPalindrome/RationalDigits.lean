import MathProblems.CantorPalindrome.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CantorPalindrome

open scoped BigOperators

/-- Multiplication by the base advances the fractional remainder. -/
private theorem fract_mul_base (x : ℝ) :
    Int.fract (x * 3) = Int.fract (Int.fract x * 3) := by
  have h : x * 3 = Int.fract x * 3 + ((⌊x⌋ * 3 : ℤ) : ℝ) := by
    push_cast
    rw [Int.fract]
    ring
  rw [h, Int.fract_add_intCast]

/-- The canonical digit at position `i` is determined by the fractional remainder
after advancing by `i` places. -/
private theorem digits_eq_of_fract_eq {x : ℝ} (hx : 0 ≤ x) {i j : ℕ}
    (h : Int.fract (x * 3 ^ i) = Int.fract (x * 3 ^ j)) :
    Real.digits x 3 i = Real.digits x 3 j := by
  let z : ℤ := ⌊x * (3 : ℝ) ^ i⌋ - ⌊x * (3 : ℝ) ^ j⌋
  have hz : x * (3 : ℝ) ^ i = x * 3 ^ j + (z : ℝ) := by
    dsimp [z]
    push_cast
    rw [Int.fract, Int.fract] at h
    linarith
  have hs : x * (3 : ℝ) ^ (i + 1) =
      x * 3 ^ (j + 1) + ((3 * z : ℤ) : ℝ) := by
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, hz]
    push_cast
    ring
  have hf : (⌊x * (3 : ℝ) ^ (i + 1)⌋₊ : ℤ) =
      (⌊x * (3 : ℝ) ^ (j + 1)⌋₊ : ℤ) + 3 * z := by
    have hi : 0 ≤ x * (3 : ℝ) ^ (i + 1) := by positivity
    have hj : 0 ≤ x * (3 : ℝ) ^ (j + 1) := by positivity
    rw [Int.natCast_floor_eq_floor hi, Int.natCast_floor_eq_floor hj, hs, Int.floor_add_intCast]
  apply Fin.ext
  simp only [Real.digits, Fin.val_ofNat, Nat.cast_ofNat]
  omega

/-- The canonical digits of any rational shift, including a negative shift, are
eventually periodic. The states are residues modulo the denominator of its
fractional part. -/
theorem rational_ternaryDigits_eventuallyPeriodic (τ : ℚ) :
    ∃ N P : ℕ, 0 < P ∧ ∀ i ≥ N,
      ternaryDigits (τ : ℝ) (i + P) = ternaryDigits (τ : ℝ) i := by
  let q := Int.fract τ
  let x : ℝ := q
  have hx : x = Int.fract (τ : ℝ) := Rat.cast_fract τ
  have hnonneg : 0 ≤ x := by rw [hx]; exact Int.fract_nonneg _
  let num (i : ℕ) : ℤ := q.num * (3 : ℤ) ^ i
  let r (i : ℕ) : Fin q.den :=
    ⟨(num i % (q.den : ℤ)).toNat, by
      have hpos : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
      have hlo := Int.emod_nonneg (num i) hpos.ne'
      have hhi := Int.emod_lt_of_pos (num i) hpos
      omega⟩
  have hremainder (i : ℕ) :
      Int.fract (x * 3 ^ i) = ((r i).val : ℝ) / (q.den : ℝ) := by
    have hxratio : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast] using
        congrArg (fun s : ℚ => (s : ℝ)) q.num_div_den.symm
    have hscale : x * (3 : ℝ) ^ i = (num i : ℝ) / (q.den : ℝ) := by
      change (q : ℝ) * (3 : ℝ) ^ i = (num i : ℝ) / (q.den : ℝ)
      rw [hxratio]
      dsimp [num]
      push_cast
      ring
    rw [hscale, Int.fract_div_intCast_eq_div_intCast_mod]
    have hpos : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
    have hr : ((r i).val : ℤ) = num i % (q.den : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    exact congrArg (fun n : ℤ => (n : ℝ) / (q.den : ℝ)) hr.symm
  obtain ⟨a, b, hab, hr⟩ := Finite.exists_ne_map_eq_of_infinite r
  let N := min a b
  let M := max a b
  have hNM : N < M := by
    dsimp [N, M]
    omega
  have hrNM : r N = r M := by
    rcases le_total a b with h | h
    · simpa [N, M, min_eq_left h, max_eq_right h] using hr
    · simpa [N, M, min_eq_right h, max_eq_left h] using hr.symm
  let P := M - N
  have hP : 0 < P := by dsimp [P]; omega
  have hNP : N + P = M := by dsimp [P]; omega
  have hrep (k : ℕ) : Int.fract (x * 3 ^ (N + k + P)) =
      Int.fract (x * 3 ^ (N + k)) := by
    induction k with
    | zero =>
      simpa [hNP, hremainder] using
        congrArg (fun s : Fin q.den => (s.val : ℝ) / (q.den : ℝ)) hrNM.symm
    | succ k ih =>
      have ha : N + (k + 1) + P = (N + k + P) + 1 := by omega
      have hb : N + (k + 1) = (N + k) + 1 := by omega
      rw [ha, hb, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc,
        fract_mul_base (x * 3 ^ (N + k + P)), fract_mul_base (x * 3 ^ (N + k)), ih]
  refine ⟨N, P, hP, ?_⟩
  intro i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simpa [ternaryDigits, hx] using digits_eq_of_fract_eq hnonneg (hrep k)

/-- The rational value of a finite initial digit block. -/
private def rationalBlock (w : TernaryWord) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, ((w i).val : ℚ) * ((3 : ℚ) ^ (i + 1))⁻¹

private theorem cast_rationalBlock (w : TernaryWord) (n : ℕ) :
    (rationalBlock w n : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm w i := by
  push_cast [rationalBlock, Real.ofDigitsTerm]; rfl

/-- The value of an eventually periodic ternary word is rational, whether or not
the word is the canonical representation. -/
theorem exists_rat_of_eventuallyPeriodic (w : TernaryWord)
    (h : ∃ N P : ℕ, 0 < P ∧ ∀ i ≥ N, w (i + P) = w i) :
    ∃ q : ℚ, (q : ℝ) = Real.ofDigits w := by
  obtain ⟨N, P, hP, hper⟩ := h
  let t : TernaryWord := fun i => w (i + N)
  have ht : (fun i => t (i + P)) = t := by
    funext i
    change w (i + P + N) = w (i + N)
    rw [show i + P + N = (i + N) + P by omega, hper (i + N) (by omega)]
  have hpow : (1 : ℝ) < (3 : ℝ) ^ P := one_lt_pow₀ (by norm_num) hP.ne'
  have hinv : ((3 : ℝ) ^ P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  let B : ℚ := rationalBlock t P / (1 - ((3 : ℚ) ^ P)⁻¹)
  have hB : (B : ℝ) = Real.ofDigits t := by
    have htail := Real.ofDigits_eq_sum_add_ofDigits t P
    rw [ht, ← cast_rationalBlock] at htail
    push_cast [B]
    apply (div_eq_iff (sub_ne_zero.mpr hinv.ne')).mpr
    rw [mul_sub, mul_one, mul_comm (Real.ofDigits t)]
    linarith
  refine ⟨rationalBlock w N + ((3 : ℚ) ^ N)⁻¹ * B, ?_⟩
  push_cast
  rw [cast_rationalBlock, hB, Real.ofDigits_eq_sum_add_ofDigits w N]
  simp only [Nat.cast_ofNat, t]

end CantorPalindrome
