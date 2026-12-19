import MathProblems.SymmetricUnitaryReduction.Fourier
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Symmetry and both unitary identities of the Fourier circulant. -/

open scoped BigOperators Matrix

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

/-- The normalized coefficients of a unimodular spectrum have delta autocorrelation. -/
theorem coeff_delta_correlation (μ : ZMod n → ℂ) (hμ : Admissible μ) (w : ZMod n) :
    (∑ d : ZMod n, coeff μ d * star (coeff μ (d+w))) = if w = 0 then 1 else 0 := by
  rw [coeff_correlation]
  have hu (l : ZMod n) : μ l * star (μ l) = 1 := mul_star_of_norm_one (hμ.1 l)
  have hs (l : ZMod n) : -(l*w) = (-w)*l := by ring
  simp_rw [hu, one_mul, hs]
  rw [sum_chi]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  by_cases hw : w = 0 <;> simp [hw, hn]

/-- An even spectrum gives a symmetric circulant matrix. -/
theorem circ_transpose (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    (circ μ).transpose = circ μ := by
  ext a b
  change coeff μ (a-b) = coeff μ (b-a)
  rw [show a-b = -(b-a) by ring, coeff_even μ hμ]

/-- The circulant times its conjugate transpose is the identity. -/
theorem circ_mul_conjTranspose (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    circ μ * (circ μ).conjTranspose = 1 := by
  ext a b
  change (∑ x : ZMod n, coeff μ (x-a) * star (coeff μ (x-b))) =
    (1 : Matrix (ZMod n) (ZMod n) ℂ) a b
  calc
    _ = ∑ d : ZMod n, coeff μ ((d+a)-a) * star (coeff μ ((d+a)-b)) :=
      (Equiv.sum_comp (Equiv.addRight a) (fun x => coeff μ (x-a) * star (coeff μ (x-b)))).symm
    _ = ∑ d : ZMod n, coeff μ d * star (coeff μ (d+(a-b))) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have h₁ : d+a-a = d := by ring
      have h₂ : d+a-b = d+(a-b) := by ring
      rw [h₁, h₂]
    _ = _ := by
      rw [coeff_delta_correlation μ hμ, Matrix.one_apply]
      simp [sub_eq_zero]

/-- Its conjugate transpose times the circulant is also the identity. -/
theorem circ_conjTranspose_mul (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    (circ μ).conjTranspose * circ μ = 1 := by
  have hct : ((circ μ).conjTranspose).transpose = (circ μ).conjTranspose := by
    ext a b
    change star ((circ μ) a b) = star ((circ μ) b a)
    exact congrArg star (congrFun (congrFun (circ_transpose μ hμ) b) a)
  simpa only [Matrix.transpose_mul, Matrix.transpose_one, circ_transpose μ hμ, hct] using
    congrArg Matrix.transpose (circ_mul_conjTranspose μ hμ)

end SymmetricUnitaryReduction
