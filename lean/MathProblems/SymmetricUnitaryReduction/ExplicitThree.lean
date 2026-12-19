import MathProblems.SymmetricUnitaryReduction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SymmetricUnitaryReduction

/-- The two real parameters in the three-dimensional spectra. -/
noncomputable def threeA : ℝ := 2 * Real.sqrt 3 + Real.sqrt 15
noncomputable def threeB : ℝ := -2 * Real.sqrt 3 + Real.sqrt 15

theorem threeA_mul_threeB : threeA * threeB = 3 := by
  unfold threeA threeB
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

theorem threeB_sub_threeA : threeB - threeA = -4 * Real.sqrt 3 := by
  unfold threeB threeA
  ring

/-- The two real affine terms have equal norms, giving a unit phase. -/
noncomputable def threeZ (x : ℝ) : ℂ :=
  (-3 + Complex.I * (x : ℂ)) / (3 + Complex.I * (x : ℂ))

theorem threeZ_denom_ne (x : ℝ) : (3 + Complex.I * (x : ℂ)) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num [Complex.mul_re] at hr

theorem threeZ_norm (x : ℝ) : ‖threeZ x‖ = 1 := by
  let a : ℂ := -3 + Complex.I * (x : ℂ)
  let b : ℂ := 3 + Complex.I * (x : ℂ)
  have hsq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
    rw [pow_two, pow_two, Complex.norm_mul_self_eq_normSq,
      Complex.norm_mul_self_eq_normSq]
    simp [a, b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hn : ‖a‖ = ‖b‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (norm_nonneg b)] using
      congrArg Real.sqrt hsq
  change ‖a / b‖ = 1
  rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr (threeZ_denom_ne x))]

theorem one_sub_threeZ (x : ℝ) :
    1 - threeZ x = 6 / (3 + Complex.I * (x : ℂ)) := by
  unfold threeZ
  field_simp [threeZ_denom_ne x]
  ring

theorem one_sub_threeZ_ne (x : ℝ) : 1 - threeZ x ≠ 0 := by
  rw [one_sub_threeZ]
  exact div_ne_zero (by norm_num) (threeZ_denom_ne x)

/-- A quotient without the unit-phase denominator. -/
noncomputable def threeRatio (x : ℝ) : ℂ := (-1 + Complex.I * (x : ℂ)) / 2

theorem threeZ_ratio (x : ℝ) : (1 + 2 * threeZ x) / (1 - threeZ x) = threeRatio x := by
  apply (div_eq_iff (one_sub_threeZ_ne x)).2
  unfold threeRatio threeZ
  field_simp [threeZ_denom_ne x]
  ring

private theorem threeZ_cross (x : ℝ) : 1 + 2 * threeZ x = threeRatio x * (1 - threeZ x) :=
  (div_eq_iff (one_sub_threeZ_ne x)).mp (threeZ_ratio x)

/-- The positive-exponent primitive cube root of unity. -/
noncomputable def threeOmega : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

private theorem sqrtThree_sqC : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))

theorem three_chi_one : chi (1 : ZMod 3) = threeOmega := by
  change ZMod.stdAddChar (1 : ZMod 3) = _
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by rfl, ZMod.stdAddChar_coe]
  norm_num only [Int.cast_one, Nat.cast_ofNat, mul_one]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 =
    ((2 * (Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_mul, Real.sin_two_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold threeOmega
  push_cast
  ring

theorem threeOmega_sq : threeOmega ^ 2 = -1 - threeOmega := by
  calc
    threeOmega ^ 2 =
        (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) +
          (Complex.I * Complex.I) * ((Real.sqrt 3 : ℝ) : ℂ)^2) / 4 := by
      unfold threeOmega
      ring
    _ = -1 - threeOmega := by
      rw [Complex.I_mul_I, sqrtThree_sqC]
      unfold threeOmega
      ring

private theorem three_star_Omega : star threeOmega = threeOmega ^ 2 := by
  rw [threeOmega_sq]
  change starRingEnd ℂ threeOmega = _
  have h2 : (starRingEnd ℂ) 2 = 2 := star_ofNat 2
  simp [threeOmega, h2]
  ring

private theorem three_chi_zero : chi (0 : ZMod 3) = 1 := by
  change ZMod.stdAddChar (0 : ZMod 3) = 1
  exact (ZMod.stdAddChar (N := 3)).map_zero_eq_one

theorem three_chi_two : chi (2 : ZMod 3) = threeOmega ^ 2 := by
  have h : chi ((1 : ZMod 3) + 1) = chi (1 : ZMod 3) * chi (1 : ZMod 3) :=
    (ZMod.stdAddChar (N := 3)).map_add_eq_mul 1 1
  change chi (2 : ZMod 3) = _ at h
  rw [three_chi_one, ← pow_two] at h
  exact h

/-- The radical expression is the primitive root, not its conjugate. -/
theorem threeOmega_primitive : IsPrimitiveRoot threeOmega 3 := by
  have hpow (k : ℕ) : chi (k : ZMod 3) = threeOmega ^ k := by
    have h := (ZMod.stdAddChar (N := 3)).map_nsmul_eq_pow k (1 : ZMod 3)
    change chi (k • (1 : ZMod 3)) = chi (1 : ZMod 3) ^ k at h
    rw [three_chi_one] at h
    simpa only [nsmul_eq_mul, mul_one] using h
  constructor
  · rw [← hpow, ZMod.natCast_self, three_chi_zero]
  · intro k hk
    rw [← hpow] at hk
    exact (ZMod.natCast_eq_zero_iff k 3).mp
      (ZMod.injective_stdAddChar (hk.trans three_chi_zero.symm))

private theorem ratio_conj (x : ℝ) : star (threeRatio x) = (-1 - Complex.I * (x : ℂ)) / 2 := by
  change starRingEnd ℂ (threeRatio x) = _
  have h2 : (starRingEnd ℂ) 2 = 2 := star_ofNat 2
  simp [threeRatio, h2]
  ring

theorem three_ratio_product :
    threeRatio threeA * star (threeRatio threeB) = -2 * threeOmega := by
  rw [ratio_conj, threeRatio]
  have hab : (threeA : ℂ) * (threeB : ℂ) = 3 := by exact_mod_cast threeA_mul_threeB
  have hba : (threeB : ℂ) - (threeA : ℂ) = (-4 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast threeB_sub_threeA
  calc
    (-1 + Complex.I * (threeA : ℂ)) / 2 * ((-1 - Complex.I * (threeB : ℂ)) / 2) =
        (1 - (Complex.I * Complex.I) * ((threeA : ℂ) * (threeB : ℂ)) +
          Complex.I * ((threeB : ℂ) - (threeA : ℂ))) / 4 := by ring
    _ = -2 * threeOmega := by
      rw [Complex.I_mul_I, hab, hba]
      unfold threeOmega
      ring

theorem three_ratio_product_exact :
    threeRatio threeA * star (threeRatio threeB) = 1 - Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [three_ratio_product]
  unfold threeOmega
  ring

theorem three_scalar_numerator :
    (1 + 2 * threeZ threeA) * star (1 + 2 * threeZ threeB) +
      2 * threeOmega * (1 - threeZ threeA) * star (1 - threeZ threeB) = 0 := by
  rw [threeZ_cross threeA, threeZ_cross threeB, star_mul]
  calc
    threeRatio threeA * (1 - threeZ threeA) *
        (star (1 - threeZ threeB) * star (threeRatio threeB)) +
        2 * threeOmega * (1 - threeZ threeA) * star (1 - threeZ threeB) =
          (threeRatio threeA * star (threeRatio threeB) + 2 * threeOmega) *
            (1 - threeZ threeA) * star (1 - threeZ threeB) := by ring
    _ = 0 := by rw [three_ratio_product]; ring

private theorem three_scalar_numerator_rev :
    (1 + 2 * threeZ threeB) * star (1 + 2 * threeZ threeA) +
      2 * threeOmega ^ 2 * (1 - threeZ threeB) * star (1 - threeZ threeA) = 0 := by
  have h := congrArg (star : ℂ → ℂ) three_scalar_numerator
  simp only [star_add, star_mul, star_star, star_zero, star_one, star_ofNat,
     three_star_Omega] at h ⊢
  linear_combination h

/-- The symmetrically placed spectrum (1,z,z). -/
noncomputable def threeSpec (z : ℂ) (l : ZMod 3) : ℂ := if l = 0 then 1 else z

@[simp] private theorem threeSpec_0 (z : ℂ) : threeSpec z 0 = 1 := by simp [threeSpec]
@[simp] private theorem threeSpec_1 (z : ℂ) : threeSpec z 1 = z := by
  simp [threeSpec, show (1 : ZMod 3) ≠ 0 by decide]
@[simp] private theorem threeSpec_2 (z : ℂ) : threeSpec z 2 = z := by
  simp [threeSpec, show (2 : ZMod 3) ≠ 0 by decide]

private theorem sum_three (f : ZMod 3 → ℂ) : ∑ x, f x = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide +kernel]
  simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, Finset.sum_insert, add_assoc]

theorem three_coeff_zero (z : ℂ) : coeff (threeSpec z) 0 = (1 + 2*z)/3 := by
  unfold coeff
  rw [sum_three]
  simp only [mul_zero, three_chi_zero, mul_one, threeSpec_0, threeSpec_1, threeSpec_2]
  norm_num
  ring

theorem three_coeff_one (z : ℂ) : coeff (threeSpec z) 1 = (1-z)/3 := by
  unfold coeff
  rw [sum_three]
  simp only [mul_one, three_chi_zero, three_chi_one, three_chi_two,
    threeSpec_0, threeSpec_1, threeSpec_2, threeOmega_sq]
  norm_num
  ring

theorem three_coeff_two (z : ℂ) : coeff (threeSpec z) 2 = (1-z)/3 := by
  unfold coeff
  rw [sum_three]
  simp only [zero_mul, one_mul, show (2 : ZMod 3) * 2 = 1 by decide,
    three_chi_zero, three_chi_one, three_chi_two,
    threeSpec_0, threeSpec_1, threeSpec_2, threeOmega_sq]
  norm_num
  ring

def threeC (i : Fin 2) : ZMod 3 := if i = 0 then 0 else 1
noncomputable def threeMu (i : Fin 2) : ZMod 3 → ℂ :=
  threeSpec (threeZ (if i = 0 then threeA else threeB))

theorem threeC_injective : Function.Injective threeC := by
  unfold Function.Injective
  decide +kernel

theorem threeMu_admissible (i : Fin 2) : Admissible (threeMu i) := by
  constructor
  · intro l
    unfold threeMu threeSpec
    split <;> simp [threeZ_norm]
  · intro l
    simp [threeMu, threeSpec]

private theorem three_scalar_01 :
    scalar (2 : ZMod 3) 0 1 (threeSpec (threeZ threeA)) (threeSpec (threeZ threeB)) = 0 := by
  unfold scalar
  rw [sum_three]
  rw [show (0 - 1 : ZMod 3) * 2 * 0^2 = 0 by decide,
    show (0 - 1 : ZMod 3) * 2 * 1^2 = 1 by decide,
    show (0 - 1 : ZMod 3) * 2 * 2^2 = 1 by decide]
  rw [three_chi_zero, three_chi_one, three_coeff_zero, three_coeff_zero,
    three_coeff_one, three_coeff_one, three_coeff_two, three_coeff_two]
  simp only [star_div₀, star_ofNat]
  linear_combination three_scalar_numerator / 9

private theorem three_scalar_10 :
    scalar (2 : ZMod 3) 1 0 (threeSpec (threeZ threeB)) (threeSpec (threeZ threeA)) = 0 := by
  unfold scalar
  rw [sum_three]
  rw [show (1 - 0 : ZMod 3) * 2 * 0^2 = 0 by decide,
    show (1 - 0 : ZMod 3) * 2 * 1^2 = 2 by decide,
    show (1 - 0 : ZMod 3) * 2 * 2^2 = 2 by decide]
  rw [three_chi_zero, three_chi_two, three_coeff_zero, three_coeff_zero,
    three_coeff_one, three_coeff_one, three_coeff_two, three_coeff_two]
  simp only [star_div₀, star_ofNat]
  linear_combination three_scalar_numerator_rev / 9

theorem three_scalar_offDiagonal (i j : Fin 2) (h : i ≠ j) :
    scalar (2 : ZMod 3) (threeC i) (threeC j) (threeMu i) (threeMu j) = 0 := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · simpa [threeC, threeMu] using three_scalar_01
  · simpa [threeC, threeMu] using three_scalar_10
  · exact (h rfl).elim

end SymmetricUnitaryReduction
