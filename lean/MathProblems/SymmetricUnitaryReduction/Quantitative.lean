import MathProblems.SymmetricUnitaryReduction.Factorization
import MathProblems.SymmetricUnitaryReduction.Fourier

open scoped BigOperators
namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 400000 in
/-- A squared norm version of the orbit recovery identity, with no coprimality premise. -/
theorem hs_quantitative (r : ZMod n) (hr : 2 * r = 1) (c c' u : ZMod n)
    (μ ν : ZMod n → ℂ) :
    (∑ t : ZMod n, ‖hs (mat c μ t) (mat c' ν u)‖ ^ 2) =
      (n : ℝ)^2 * ‖scalar r c c' μ ν‖ ^ 2 := by
  classical
  let ψ : ZMod n → ℂ := fun s => chi ((c-c')*r*s^2)
  have hψ : Admissible ψ := by
    constructor
    · intro s; exact norm_chi _
    · intro s; simp [ψ]
  have hG (t : ZMod n) :
      (∑ s : ZMod n, chi ((t-u)*s + (c-c')*r*s^2)) = (n : ℂ) * coeff ψ (t-u) := by
    unfold coeff
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_mul]
    apply Finset.sum_congr rfl
    intro s _
    change _ = chi ((c-c')*r*s^2) * chi (s*(t-u))
    rw [← chi_add]
    congr 1
    ring
  have hE : (∑ t : ZMod n, ‖coeff ψ t‖ ^ 2) = 1 := by
    have h := congrArg Complex.re (coeff_energy ψ hψ)
    have hz (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' z
    simpa only [hz, Complex.re_sum, Complex.ofReal_re, Complex.one_re] using h
  let f : ZMod n → ℝ := fun t => ‖coeff ψ t‖ ^ 2
  have hc : (∑ t : ZMod n, f ((Equiv.addRight (-u)) t)) = ∑ t : ZMod n, f t :=
    Equiv.sum_comp (Equiv.addRight (-u)) f
  have hT : (∑ t : ZMod n, f (t - u)) = 1 := by
    have he : (∑ t : ZMod n, f (t-u)) =
        ∑ t : ZMod n, f (Equiv.addRight (-u) t) := by
      apply Finset.sum_congr rfl
      intro t _
      change f (t-u) = f (t + -u)
      rw [sub_eq_add_neg]
    exact he.trans (hc.trans hE)
  let A := (n : ℝ)^2 * ‖scalar r c c' μ ν‖ ^ 2
  calc
    _ = ∑ t : ZMod n, A * f (t - u) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hs_factor r hr, hG t]
      change _ = ((n : ℝ)^2 * ‖scalar r c c' μ ν‖ ^ 2) * ‖coeff ψ (t-u)‖ ^ 2
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, hT, mul_one]

end SymmetricUnitaryReduction
