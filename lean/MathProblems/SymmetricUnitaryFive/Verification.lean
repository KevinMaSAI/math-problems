import MathProblems.SymmetricUnitaryFive.Certificates
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

namespace SymmetricUnitaryFive
open scoped BigOperators

namespace Exact

noncomputable section

theorem eval_powerW (n : ℕ) : eval omega S (powerW n) = omega ^ n := by
  have h : ∀ k : ℕ, k < 5 → eval omega S (powerW k) = omega ^ k := by
    intro k hk
    interval_cases k <;> norm_num [powerW, eval, Cyc.eval]
  calc
    eval omega S (powerW n) = eval omega S (powerW (n % 5)) := by
      simp [powerW]
    _ = omega ^ (n % 5) := h _ (Nat.mod_lt _ (by decide))
    _ = omega ^ n := by
      conv_rhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, omega_pow_five, one_pow, mul_one]

theorem eval_muInt : eval omega S muInt = muNumerator := by
  norm_num [muInt, eval, Cyc.eval, muNumerator]; ring

theorem eval_vInt : eval omega S vInt = vNumerator := by
  norm_num [vInt, eval, Cyc.eval, vNumerator]; ring

theorem eval_sumFive (f : Fin 5 → Elt) :
    eval omega S (sumFive f) = sumFive (fun i => eval omega S (f i)) := by
  simp only [sumFive, eval_add]

theorem eval_numerator (i : Fin 15) (a b : Fin 5) :
    eval omega S (numerator i a b) = 220 * explicitMatrices i a b := by
  rw [← complexNumerator_eq]
  unfold numerator complexNumerator entryNumerator
  simp only [eval_mul omega S omega_pow_five s_sq, eval_powerW]
  split_ifs <;> simp [eval_add, eval_sub, eval_vInt, eval_ofInt, eval_mul omega S omega_pow_five s_sq,
    eval_powerW, sumFive, spectralNumerator, eval_muInt, *]

private theorem eval_pair (i j : Fin 15) (a b c d : Fin 5) :
    eval omega S (cachedNumerator i a b * star (cachedNumerator j c d)) =
      48400 * (explicitMatrices i a b * star (explicitMatrices j c d)) := by
  rw [cachedNumerator_eq, cachedNumerator_eq, eval_mul omega S omega_pow_five s_sq,
    eval_star omega S omega_pow_five omega_conj s_conj, eval_numerator, eval_numerator]
  change 220 * explicitMatrices i a b *
    (starRingEnd ℂ) (220 * explicitMatrices j c d) =
      48400 * (explicitMatrices i a b * (starRingEnd ℂ) (explicitMatrices j c d))
  rw [map_mul, map_ofNat]
  ring

end
end Exact

noncomputable section

theorem explicit_symmetry (i : Fin 15) :
    (explicitMatrices i).transpose = explicitMatrices i := by
  ext a b
  change explicitMatrices i b a = explicitMatrices i a b
  have h := Exact.eval_eq_of_isZero_sub omega S omega_sum
    (Exact.cachedNumerator i b a) (Exact.cachedNumerator i a b) (Exact.symmetry_certificate i b a)
  simp only [Exact.cachedNumerator_eq, Exact.eval_numerator] at h
  exact mul_left_cancel₀ (by norm_num : (220 : ℂ) ≠ 0) h

theorem explicit_unitarity (i : Fin 15) :
    explicitMatrices i * (explicitMatrices i).conjTranspose = 1 := by
  ext a b
  have hz := Exact.eval_eq_zero_of_isZero omega S omega_sum
    (Exact.unitarityResidual i a b) (Exact.unitarity_certificate i a b)
  simp only [Exact.unitarityResidual, Exact.eval_sub, Exact.eval_sumFive,
    Exact.eval_ofInt, Exact.eval_pair, sumFive_eq_sum, ← Finset.mul_sum] at hz
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  apply mul_left_cancel₀ (by norm_num : (48400 : ℂ) ≠ 0)
  refine (sub_eq_zero.mp hz).trans ?_
  by_cases h : a = b <;> norm_num [h]

theorem explicit_unitarity_other (i : Fin 15) :
    (explicitMatrices i).conjTranspose * explicitMatrices i = 1 := by
  exact mul_eq_one_comm.mp (explicit_unitarity i)

theorem explicit_gram (i j : Fin 15) :
    Matrix.trace (explicitMatrices i * (explicitMatrices j).conjTranspose) =
      if i = j then (5 : ℂ) else 0 := by
  have hz := Exact.eval_eq_zero_of_isZero omega S omega_sum
    (Exact.gramResidual i j) (Exact.gram_certificate i j)
  simp only [Exact.gramResidual, Exact.eval_sub, Exact.eval_sumFive,
    Exact.eval_ofInt, Exact.eval_pair, sumFive_eq_sum, ← Finset.mul_sum] at hz
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply mul_left_cancel₀ (by norm_num : (48400 : ℂ) ≠ 0)
  refine (sub_eq_zero.mp hz).trans ?_
  by_cases h : i = j <;> norm_num [h]

end
end SymmetricUnitaryFive
