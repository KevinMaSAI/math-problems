import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace SymmetricUnitaryFive

/-- The primitive fifth root in the upper half-plane used in the manuscript. -/
def omega : ℂ := Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)

/-- The purely imaginary square root used in the coefficient formulas. -/
def S : ℂ := Complex.I * (Real.sqrt (11 - 4 * Real.sqrt 5) : ℂ)

theorem omega_pow_five : omega ^ 5 = 1 := by
  unfold omega
  calc
    _ = Complex.exp ((5 : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) := by
      simpa using
        (Complex.exp_nat_mul (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) 5).symm
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    _ = 1 := Complex.exp_two_pi_mul_I

theorem omega_re : omega.re = (Real.sqrt 5 - 1) / 4 := by
  rw [omega, Complex.exp_ofReal_mul_I_re]
  have hs : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith only [hs]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have hr := omega_re
  rw [h, Complex.one_re] at hr
  have hs : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heq : Real.sqrt (5 : ℝ) = 5 := by linarith only [hr]
  norm_num [heq] at hs

theorem omega_sum : 1 + omega + omega ^ 2 + omega ^ 3 + omega ^ 4 = 0 := by
  have h : (1 + omega + omega ^ 2 + omega ^ 3 + omega ^ 4) * (omega - 1) = 0 := by
    calc
      _ = omega ^ 5 - 1 := by ring
      _ = 0 := by rw [omega_pow_five, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr omega_ne_one)

theorem omega_conj : star omega = omega ^ 4 := by
  have h : star omega * omega = 1 := by
    unfold omega
    change (starRingEnd ℂ) (Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) = 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_add_cancel,
      Complex.exp_zero]
  have hp : omega ^ 4 * omega = 1 := by
    rw [← pow_succ, omega_pow_five]
  exact mul_right_cancel₀ (by exact Complex.exp_ne_zero _) (h.trans hp.symm)

theorem s_conj : star S = -S := by
  change (starRingEnd ℂ) (Complex.I * (Real.sqrt (11 - 4 * Real.sqrt 5) : ℂ)) =
    -(Complex.I * (Real.sqrt (11 - 4 * Real.sqrt 5) : ℂ))
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem s_sq : S ^ 2 = 8 * omega + 8 * omega ^ 4 - 7 := by
  have hs : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrad : 0 ≤ 11 - 4 * Real.sqrt (5 : ℝ) := by
    nlinarith only [hs, sq_nonneg (Real.sqrt (5 : ℝ) - 2)]
  have hsqr : (Real.sqrt (11 - 4 * Real.sqrt (5 : ℝ))) ^ 2 = 11 - 4 * Real.sqrt 5 :=
    Real.sq_sqrt hrad
  have hreal : (Real.sqrt (11 - 4 * Real.sqrt (5 : ℝ)) : ℂ) ^ 2 =
      11 - 4 * (Real.sqrt (5 : ℝ) : ℂ) := by
    exact_mod_cast hsqr
  have hone : S ^ 2 = 4 * (Real.sqrt (5 : ℝ) : ℂ) - 11 := by
    rw [S, mul_pow, Complex.I_sq, hreal]
    ring
  have hsum : omega + star omega = ((2 * omega.re : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [two_mul]
  rw [hone, ← omega_conj]
  calc
    _ = 8 * ((2 * omega.re : ℝ) : ℂ) - 7 := by
      rw [omega_re]
      push_cast
      ring
    _ = _ := by rw [← hsum]; ring

end SymmetricUnitaryFive
