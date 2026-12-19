import MathProblems.SymmetricUnitaryReduction.Basic

/-! Finite Fourier inversion and Parseval for the manuscript normalization.
The modulus is only required to be nonzero; no primality is used. -/

open scoped BigOperators

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

private theorem modulus_ne_zero : (n : ℂ) ≠ 0 := by
  exact_mod_cast (NeZero.ne n)

private theorem chi_sub_product (r l d : ZMod n) :
    chi (r*d) * chi (-(l*d)) = chi ((r-l)*d) := by
  rw [← chi_add]
  apply congrArg chi
  ring

/-- Inversion of the transform with the positive character and the factor (1/n). -/
theorem coeff_inversion (μ : ZMod n → ℂ) (l : ZMod n) :
    (∑ d : ZMod n, coeff μ d * chi (-(l*d))) = μ l := by
  calc
    _ = (n : ℂ)⁻¹ * ∑ d : ZMod n, ∑ r : ZMod n, μ r * chi ((r-l)*d) := by
      simp only [coeff, Finset.mul_sum, Finset.sum_mul, mul_assoc, chi_sub_product]
    _ = (n : ℂ)⁻¹ * ∑ r : ZMod n, μ r * (∑ d : ZMod n, chi ((r-l)*d)) := by
      apply congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z)
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (n : ℂ)⁻¹ * (μ l * (n : ℂ)) := by
      simp_rw [sum_chi, sub_eq_zero, mul_ite, mul_zero]
      simp
    _ = μ l := by
      rw [mul_comm (μ l), ← mul_assoc, inv_mul_cancel₀ modulus_ne_zero, one_mul]

/-- The inverse Fourier identity in the other order of composition. -/
theorem coeff_inverse (f : ZMod n → ℂ) (d : ZMod n) :
    coeff (fun l => ∑ r : ZMod n, f r * chi (-(l*r))) d = f d := by
  have hchar (l r : ZMod n) : chi (-(l*r)) * chi (l*d) = chi ((d-r)*l) := by
    rw [← chi_add]
    apply congrArg chi
    ring
  calc
    _ = (n : ℂ)⁻¹ * ∑ l : ZMod n, ∑ r : ZMod n, f r * chi ((d-r)*l) := by
      simp only [coeff, Finset.sum_mul, mul_assoc, hchar]
    _ = (n : ℂ)⁻¹ * ∑ r : ZMod n, f r * (∑ l : ZMod n, chi ((d-r)*l)) := by
      apply congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z)
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (n : ℂ)⁻¹ * (f d * (n : ℂ)) := by
      simp_rw [sum_chi, sub_eq_zero, mul_ite, mul_zero]
      simp
    _ = f d := by
      rw [mul_comm (f d), ← mul_assoc, inv_mul_cancel₀ modulus_ne_zero, one_mul]

/-- Every vector is the normalized Fourier transform of its inverse. -/
theorem coeff_surjective : Function.Surjective (coeff (n := n)) := by
  intro f
  exact ⟨fun l => ∑ r : ZMod n, f r * chi (-(l*r)), funext (coeff_inverse f)⟩

/-- The normalized finite Fourier transform is injective. -/
theorem coeff_injective : Function.Injective (coeff (n := n)) := by
  intro μ ν h
  funext l
  rw [← coeff_inversion μ l, ← coeff_inversion ν l, h]

private theorem star_coeff (ν : ZMod n → ℂ) (d : ZMod n) :
    star (coeff ν d) = (n : ℂ)⁻¹ * ∑ r : ZMod n, star (ν r) * chi (-(r*d)) := by
  rw [coeff, star_mul, mul_comm]
  simp only [star_sum, star_inv₀, star_natCast, star_mul, ← chi_neg]
  apply congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z)
  refine Finset.sum_congr rfl fun r _ => ?_
  exact mul_comm _ _

/-- Shifted finite Parseval identity; also the correlation formula for circulants. -/
theorem coeff_correlation (μ ν : ZMod n → ℂ) (w : ZMod n) :
    (∑ d : ZMod n, coeff μ d * star (coeff ν (d+w))) =
      (n : ℂ)⁻¹ * ∑ l : ZMod n, μ l * star (ν l) * chi (-(l*w)) := by
  calc
    _ = (n : ℂ)⁻¹ * ∑ d : ZMod n, ∑ l : ZMod n,
        (coeff μ d * chi (-(l*d))) * (star (ν l) * chi (-(l*w))) := by
      simp only [star_coeff, Finset.mul_sum, mul_assoc]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => ?_
      rw [show -(l*(d+w)) = -(l*d) + -(l*w) by ring, chi_add]
      ring
    _ = (n : ℂ)⁻¹ * ∑ l : ZMod n,
        (∑ d : ZMod n, coeff μ d * chi (-(l*d))) * (star (ν l) * chi (-(l*w))) := by
      apply congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z)
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      simp_rw [coeff_inversion, mul_assoc]

/-- Parseval with exactly one factor (1/n). -/
theorem coeff_parseval (μ ν : ZMod n → ℂ) :
    (∑ d : ZMod n, coeff μ d * star (coeff ν d)) =
      (n : ℂ)⁻¹ * ∑ l : ZMod n, μ l * star (ν l) := by
  simpa [chi_zero] using coeff_correlation μ ν 0

/-- For unit-modulus input, the Fourier coefficients have energy one. -/
theorem coeff_energy (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    (∑ d : ZMod n, coeff μ d * star (coeff μ d)) = 1 := by
  rw [coeff_parseval]
  have hu (l : ZMod n) : μ l * star (μ l) = 1 := mul_star_of_norm_one (hμ.1 l)
  simp only [hu, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_one]
  exact inv_mul_cancel₀ modulus_ne_zero

/-- Reflecting the input reflects its normalized Fourier transform. -/
theorem coeff_comp_neg (μ : ZMod n → ℂ) (d : ZMod n) :
    coeff (fun l => μ (-l)) d = coeff μ (-d) := by
  unfold coeff
  apply congrArg (fun z : ℂ => (n : ℂ)⁻¹ * z)
  calc
    _ = ∑ l : ZMod n, μ (-(-l)) * chi ((-l)*d) :=
      (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun l => μ (-l) * chi (l*d))).symm
    _ = _ := by simp only [neg_neg, neg_mul, mul_neg]

/-- Evenness is preserved and reflected by the normalized Fourier transform. -/
theorem coeff_even_iff (μ : ZMod n → ℂ) :
    (∀ d, coeff μ (-d) = coeff μ d) ↔ (∀ l, μ (-l) = μ l) := by
  constructor
  · intro h l
    have he : (fun r => μ (-r)) = μ :=
      coeff_injective (funext fun d => (coeff_comp_neg μ d).trans (h d))
    exact congrFun he l
  · intro h d
    calc
      _ = coeff (fun l => μ (-l)) d := (coeff_comp_neg μ d).symm
      _ = _ := by simp [h]

/-- The Fourier transform of an even spectrum is even. -/
theorem coeff_even (μ : ZMod n → ℂ) (hμ : Admissible μ) (d : ZMod n) :
    coeff μ (-d) = coeff μ d := (coeff_even_iff μ).mpr hμ.2 d

end SymmetricUnitaryReduction
