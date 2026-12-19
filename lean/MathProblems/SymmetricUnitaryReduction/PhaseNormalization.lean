import MathProblems.SymmetricUnitaryReduction.Orthogonality

open scoped BigOperators

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Multiplying a spectrum by a unit scalar preserves admissibility. -/
theorem phase_admissible (a : ℂ) (ha : ‖a‖ = 1) (μ : ZMod n → ℂ)
    (hμ : Admissible μ) : Admissible (fun l => a * μ l) := by
  refine ⟨?_, ?_⟩
  · intro l
    rw [norm_mul, ha, hμ.1, one_mul]
  · intro l
    change a * μ (-l) = a * μ l
    rw [hμ.2 l]

theorem coeff_phase (a : ℂ) (μ : ZMod n → ℂ) (d : ZMod n) :
    coeff (fun l => a * μ l) d = a * coeff μ d := by
  unfold coeff
  simp_rw [mul_assoc a]
  rw [← Finset.mul_sum]
  ring

/-- Global spectrum phases act by a scalar and its conjugate on a Gram entry.
This identity itself does not require the phases to have modulus one. -/
theorem scalar_phase (r c e : ZMod n) (a b : ℂ) (μ ν : ZMod n → ℂ) :
    scalar r c e (fun l => a * μ l) (fun l => b * ν l) =
      (a * star b) * scalar r c e μ ν := by
  unfold scalar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [coeff_phase, coeff_phase, star_mul]
  ring

theorem scalar_phase_eq_zero_iff (r c e : ZMod n) (a b : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (μ ν : ZMod n → ℂ) :
    scalar r c e (fun l => a * μ l) (fun l => b * ν l) = 0 ↔
      scalar r c e μ ν = 0 := by
  rw [scalar_phase]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb'' : b ≠ 0 := by intro h; simp [h] at hb
  have hb' : star b ≠ 0 := by
    intro h
    apply hb''
    simpa using congrArg star h
  exact mul_eq_zero.trans (or_iff_right (mul_ne_zero ha' hb'))

/-- Fix the global phase by placing the zero coordinate at one. -/
def normalizeSpectrum (μ : ZMod n → ℂ) (l : ZMod n) : ℂ := star (μ 0) * μ l

omit [NeZero n] in
theorem normalize_admissible (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    Admissible (normalizeSpectrum μ) :=
  phase_admissible _ (by simpa using hμ.1 0) μ hμ

omit [NeZero n] in
theorem normalize_zero (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    normalizeSpectrum μ 0 = 1 := by
  rw [normalizeSpectrum, mul_comm]
  exact mul_star_of_norm_one (hμ.1 0)

theorem normalize_scalar_iff (r c e : ZMod n) (μ ν : ZMod n → ℂ)
    (hμ : Admissible μ) (hν : Admissible ν) :
    scalar r c e (normalizeSpectrum μ) (normalizeSpectrum ν) = 0 ↔
      scalar r c e μ ν = 0 :=
  scalar_phase_eq_zero_iff r c e _ _ (by simpa using hμ.1 0) (by simpa using hν.1 0) μ ν

/-- Independent normalization preserves the full orthogonality criterion. -/
theorem normalize_pairwise_iff (hn : Odd n) (c : Fin (m n) → ZMod n)
    (μ : Fin (m n) → ZMod n → ℂ) (hμ : ∀ i, Admissible (μ i)) :
    PairwiseHS (family c (fun i => normalizeSpectrum (μ i))) ↔ PairwiseHS (family c μ) := by
  rw [orthogonal_iff hn c _ (fun i => normalize_admissible _ (hμ i)),
    orthogonal_iff hn c μ hμ]
  exact ⟨fun h i j hij => (normalize_scalar_iff _ _ _ _ _ (hμ i) (hμ j)).1 (h i j hij),
    fun h i j hij => (normalize_scalar_iff _ _ _ _ _ (hμ i) (hμ j)).2 (h i j hij)⟩

end SymmetricUnitaryReduction
