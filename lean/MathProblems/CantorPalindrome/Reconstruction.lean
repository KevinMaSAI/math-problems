import MathProblems.CantorPalindrome.Basic
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real reconstruction from ternary columns
The input digits are permitted to have tails of twos. Only the output
needs to be canonical, and this follows from palindrome avoidance.
-/

namespace CantorPalindrome

open scoped BigOperators

noncomputable section

/-- The integer value of the first `n` digits (leading zeros are allowed). -/
def prefixValue (w : TernaryWord) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * prefixValue w n + (w n).val

theorem scaled_prefix_sum (w : TernaryWord) (n : ℕ) :
    (3 : ℝ)^n * (∑ i ∈ Finset.range n, Real.ofDigitsTerm w i) =
      (prefixValue w n : ℝ) := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ' _ n, mul_assoc, ih]
    have hpow : (3 : ℝ)^(n+1) ≠ 0 := by positivity
    have ht : (3 : ℝ)^(n+1) * Real.ofDigitsTerm w n = ((w n).val : ℝ) := by
      change (3 : ℝ)^(n+1) * (((w n).val : ℝ) * ((3 : ℝ)^(n+1))⁻¹) = _
      rw [mul_left_comm, mul_inv_cancel₀ hpow, mul_one]
    rw [← pow_succ' _ n, ht]
    simp [prefixValue]

theorem scaled_ofDigits (w : TernaryWord) (n : ℕ) :
    (3 : ℝ)^n * Real.ofDigits w =
      (prefixValue w n : ℝ) + Real.ofDigits (fun i => w (i+n)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits w n, mul_add, scaled_prefix_sum]
  change _ + (3 : ℝ)^n * (((3 : ℝ)^n)⁻¹ * Real.ofDigits _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem ofDigits_step (w : TernaryWord) :
    3 * Real.ofDigits w = ((w 0).val : ℝ) + Real.ofDigits (fun i => w (i+1)) := by
  simpa [prefixValue] using scaled_ofDigits w 1

theorem prefixValue_digits {z : ℝ} (hz : z ∈ Set.Ico 0 1) (n : ℕ) :
    prefixValue (Real.digits z 3) n = ⌊(3 : ℝ)^n * z⌋₊ := by
  have he := (scaled_prefix_sum (Real.digits z 3) n).symm.trans
    (Real.ofDigits_digits_sum_eq (b := 3) hz n)
  exact_mod_cast he

/-- A missing maximal digit suffices for strict inequality. -/
theorem ofDigits_lt_one_of_ne_two (w : TernaryWord) (k : ℕ) (hk : w k ≠ 2) :
    Real.ofDigits w < 1 := by
  induction k generalizing w with
  | zero =>
    have hstep := ofDigits_step w
    have htail := Real.ofDigits_le_one (fun i => w (i+1))
    have hval : (w 0).val ≤ 1 := by
      have hne : (w 0).val ≠ 2 := by
        intro he
        apply hk
        exact Fin.ext he
      have := (w 0).isLt
      omega
    have hval' : ((w 0).val : ℝ) ≤ 1 := by exact_mod_cast hval
    linarith
  | succ k ih =>
    have hstep := ofDigits_step w
    have htail := ih (fun i => w (i+1)) hk
    have hval : (w 0).val ≤ 2 := by have := (w 0).isLt; omega
    have hval' : ((w 0).val : ℝ) ≤ 2 := by exact_mod_cast hval
    linarith

theorem prefixValue_floor_ofDigits (w : TernaryWord)
    (h : ∀ n, ∃ k, w (k+n) ≠ 2) (n : ℕ) :
    ⌊(3 : ℝ)^n * Real.ofDigits w⌋₊ = prefixValue w n := by
  obtain ⟨k, hk⟩ := h n
  have hlo := Real.ofDigits_nonneg (fun i => w (i+n))
  have hhi := ofDigits_lt_one_of_ne_two (fun i => w (i+n)) k hk
  have he := scaled_ofDigits w n
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) (Real.ofDigits_nonneg w))).2
  constructor <;> linarith

/-- The floor-based digits recover a stream with a nonmaximal digit in every tail. -/
theorem digits_ofDigits (w : TernaryWord) (h : ∀ n, ∃ k, w (k+n) ≠ 2) :
    Real.digits (Real.ofDigits w) 3 = w := by
  funext n
  apply Fin.ext
  change ⌊Real.ofDigits w * (3 : ℝ)^(n+1)⌋₊ % 3 = (w n).val
  rw [mul_comm, prefixValue_floor_ofDigits w h, prefixValue, Nat.add_mod]
  simp [Nat.mul_mod_right, Nat.mod_eq_of_lt (w n).isLt]

/-- An avoiding output cannot end in a constant string of any digit. -/
theorem nonconstant_tail (y : TernaryWord) (hy : PalindromeBound y 4) (d : Digit) :
    ∀ n, ∃ k, y (k+n) ≠ d := by
  intro n
  by_contra! h
  have hpal : PalindromeAt y n 5 := by
    intro j hj
    have h₁ : y (n+j) = d := by simpa [Nat.add_comm] using h j
    have h₂ : y (n+(5-1-j)) = d := by simpa [Nat.add_comm] using h (5-1-j)
    exact h₁.trans h₂.symm
  have := hy n 5 hpal
  omega

theorem prefix_carry (u a y : TernaryWord) (c : ℕ → Fin 2)
    (h : ∀ i, Column (u i) (a i) (y i) (c i) (c (i+1))) (n : ℕ) :
    (prefixValue a n : ℝ) + (prefixValue u n : ℝ) - (prefixValue y n : ℝ) =
      ((c 0).val : ℝ) * (3 : ℝ)^n - ((c n).val : ℝ) := by
  induction n with
  | zero => simp [prefixValue]
  | succ n ih =>
    have hc : ((a n).val : ℝ) + ((u n).val : ℝ) + ((c (n+1)).val : ℝ) =
        ((y n).val : ℝ) + 3 * ((c n).val : ℝ) := by
      exact_mod_cast (h n).2
    simp only [prefixValue, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    linarith only [ih, hc]

/-- One-sided bounded carries reconstruct the exact infinite real sum. -/
theorem ofDigits_carry (u a y : TernaryWord) (c : ℕ → Fin 2)
    (h : ∀ i, Column (u i) (a i) (y i) (c i) (c (i+1))) :
    Real.ofDigits a + Real.ofDigits u = ((c 0).val : ℝ) + Real.ofDigits y := by
  let D := Real.ofDigits a + Real.ofDigits u - Real.ofDigits y - ((c 0).val : ℝ)
  suffices D = 0 by dsimp [D] at this; linarith
  have hb (n : ℕ) : |(3 : ℝ)^n * D| ≤ 2 := by
    have hcarry := prefix_carry u a y c h n
    have hd : (3 : ℝ)^n * D =
        Real.ofDigits (fun i => a (i+n)) + Real.ofDigits (fun i => u (i+n)) -
          Real.ofDigits (fun i => y (i+n)) - ((c n).val : ℝ) := by
      dsimp only [D]
      rw [mul_sub, mul_sub, mul_add, scaled_ofDigits a, scaled_ofDigits u, scaled_ofDigits y]
      linarith only [hcarry]
    have hcn : (c n).val ≤ 1 := by have := (c n).isLt; omega
    have hc : ((c n).val : ℝ) ≤ 1 := by exact_mod_cast hcn
    have hcnon : (0 : ℝ) ≤ ((c n).val : ℝ) := by positivity
    rw [hd, abs_le]
    constructor <;>
      linarith only [Real.ofDigits_le_one (fun i => a (i+n)),
        Real.ofDigits_le_one (fun i => u (i+n)), Real.ofDigits_le_one (fun i => y (i+n)),
        Real.ofDigits_nonneg (fun i => a (i+n)), Real.ofDigits_nonneg (fun i => u (i+n)),
        Real.ofDigits_nonneg (fun i => y (i+n)), hc, hcnon]
  by_contra hne
  have hpos : 0 < |D| := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) / |D|)
  have hp (n : ℕ) : (n : ℝ) + 1 ≤ (3 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      linarith
  have hm : 2 < (n : ℝ) * |D| := (div_lt_iff₀ hpos).mp hn
  have hm' : (n : ℝ) * |D| ≤ (3 : ℝ)^n * |D| :=
    mul_le_mul_of_nonneg_right (by linarith only [hp n]) hpos.le
  have hbn := hb n
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3^n)] at hbn
  linarith

/-- A valid avoiding path gives a Cantor point and precisely its translated canonical digits. -/
theorem reconstruct (τ : ℝ) (a y : TernaryWord) (c : ℕ → Fin 2)
    (h : ∀ i, Column (ternaryDigits τ i) (a i) (y i) (c i) (c (i+1)))
    (hy : PalindromeBound y 4) :
    Real.ofDigits a ∈ cantorSet ∧ ternaryDigits (Real.ofDigits a + τ) = y := by
  refine ⟨ofDigits_zero_two_sequence_mem_cantorSet (fun i => (h i).1), ?_⟩
  have hc := ofDigits_carry (ternaryDigits τ) a y c h
  have hz : Int.fract τ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [show Real.ofDigits (ternaryDigits τ) = Int.fract τ from
    Real.ofDigits_digits (by decide : 1 < (3 : ℕ)) hz] at hc
  have hn := nonconstant_tail y hy 2
  obtain ⟨k, hk⟩ := hn 0
  have hlt : Real.ofDigits y < 1 := ofDigits_lt_one_of_ne_two y k (by simpa using hk)
  have hfract : Int.fract (Real.ofDigits a + τ) = Real.ofDigits y := by
    rw [← Int.fract_add_fract, hc, add_comm, Int.fract_add_natCast]
    exact Int.fract_eq_self.mpr ⟨Real.ofDigits_nonneg y, hlt⟩
  rw [ternaryDigits, hfract, digits_ofDigits y hn]

end

end CantorPalindrome
