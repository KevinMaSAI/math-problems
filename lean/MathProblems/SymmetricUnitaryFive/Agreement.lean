import MathProblems.SymmetricUnitaryFive.Construction
import Mathlib.Data.ZMod.Basic

namespace SymmetricUnitaryFive

/-- The executable cyclic difference is exactly subtraction in Z/5Z. -/
theorem cyclicDiff_zmod (a b : Fin 5) :
    (cyclicDiff a b : ZMod 5) = (b.val : ZMod 5) - (a.val : ZMod 5) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem omega_six_mul (d : ℕ) : omega ^ (6 * d) = omega ^ d := by
  rw [show 6 * d = 5 * d + d by omega, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private theorem omega_nine_mul (d : ℕ) : omega ^ (9 * d) = omega ^ (4 * d) := by
  rw [show 9 * d = 5 * d + 4 * d by omega, pow_add, pow_mul, omega_pow_five, one_pow, one_mul]

private theorem omega_twelve_mul (d : ℕ) : omega ^ (12 * d) = omega ^ (2 * d) := by
  rw [show 12 * d = 5 * (2 * d) + 2 * d by omega, pow_add, pow_mul, omega_pow_five,
    one_pow, one_mul]

/-- The third seed's permuted spectrum is the paper's k(3d). -/
theorem third_fourier_eq (d : ℕ) :
    fourierCoefficient true d = fourierCoefficient false (3 * d) := by
  simp [fourierCoefficient, ← sumFive_eq_sum, sumFive, spectrum, ← Nat.mul_assoc,
    omega_six_mul, omega_nine_mul, omega_twelve_mul]; ring

end SymmetricUnitaryFive
