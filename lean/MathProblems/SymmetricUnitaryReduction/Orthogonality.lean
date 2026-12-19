import MathProblems.SymmetricUnitaryReduction.Factorization
import MathProblems.SymmetricUnitaryReduction.Circulant
import MathProblems.SymmetricUnitaryReduction.Dimension

open scoped BigOperators

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

private noncomputable def phases (c t : ZMod n) (a : ZMod n) : ℂ :=
  chi (t * a + c * a ^ 2)

private theorem mat_diagonal (c t : ZMod n) (μ : ZMod n → ℂ) :
    mat c μ t = Matrix.diagonal (phases c t) * circ μ * Matrix.diagonal (phases c t) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change chi (t * (a+b)) * chi (c * (a^2+b^2)) * coeff μ (b-a) =
    chi (t*a+c*a^2) * coeff μ (b-a) * chi (t*b+c*b^2)
  simp only [mul_add, chi_add]
  ring

private theorem mat_diag_unitary (c t : ZMod n) :
    Matrix.diagonal (phases c t) * (Matrix.diagonal (phases c t)).conjTranspose = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun a => phases c t a * (star (phases c t)) a) = fun _ => (1 : ℂ) := by
    funext a
    exact mul_star_of_norm_one (norm_chi _)
  rw [h, Matrix.diagonal_one]

private theorem mat_diag_unitary' (c t : ZMod n) :
    (Matrix.diagonal (phases c t)).conjTranspose * Matrix.diagonal (phases c t) = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun a => (star (phases c t)) a * phases c t a) = fun _ => (1 : ℂ) := by
    funext a
    rw [mul_comm]
    exact mul_star_of_norm_one (norm_chi _)
  rw [h, Matrix.diagonal_one]

theorem mat_transpose (c t : ZMod n) (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    (mat c μ t).transpose = mat c μ t := by
  rw [mat_diagonal, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, circ_transpose μ hμ, mul_assoc]

theorem mat_mul_conjTranspose (c t : ZMod n) (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    mat c μ t * (mat c μ t).conjTranspose = 1 := by
  rw [mat_diagonal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = Matrix.diagonal (phases c t) *
      (circ μ * (Matrix.diagonal (phases c t) *
        (Matrix.diagonal (phases c t)).conjTranspose) * (circ μ).conjTranspose) *
      (Matrix.diagonal (phases c t)).conjTranspose := by simp only [mul_assoc]
    _ = 1 := by
      rw [mat_diag_unitary, mul_one, circ_mul_conjTranspose μ hμ, mul_one, mat_diag_unitary]

theorem mat_conjTranspose_mul (c t : ZMod n) (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    (mat c μ t).conjTranspose * mat c μ t = 1 := by
  rw [mat_diagonal, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = (Matrix.diagonal (phases c t)).conjTranspose *
      ((circ μ).conjTranspose * ((Matrix.diagonal (phases c t)).conjTranspose *
        Matrix.diagonal (phases c t)) * circ μ) *
      Matrix.diagonal (phases c t) := by simp only [mul_assoc]
    _ = 1 := by
      rw [mat_diag_unitary', mul_one, circ_conjTranspose_mul μ hμ, mul_one, mat_diag_unitary']

theorem scalar_diag (r c : ZMod n) (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    scalar r c c μ μ = 1 := by simpa [scalar] using coeff_energy μ hμ

theorem hs_same_orbit (r : ZMod n) (hr : 2 * r = 1) (c t u : ZMod n)
    (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    hs (mat c μ t) (mat c μ u) = if t = u then (n : ℂ) else 0 := by
  rw [hs_factor r hr, scalar_diag r c μ hμ, one_mul]
  simpa only [sub_self, zero_mul, add_zero, sub_eq_zero] using sum_chi (t-u)

theorem scalar_of_pairwise {ι : Type*} (r : ZMod n) (hr : 2 * r = 1)
    (c : ι → ZMod n) (μ : ι → ZMod n → ℂ)
    (h : PairwiseHS (fun p : ι × ZMod n => mat (c p.1) (μ p.1) p.2))
    {i j : ι} (hij : i ≠ j) :
    scalar r (c i) (c j) (μ i) (μ j) = 0 := by
  have hz (t : ZMod n) : hs (mat (c i) (μ i) t) (mat (c j) (μ j) 0) = 0 :=
    @h (i,t) (j,0) (fun he => hij (congrArg Prod.fst he))
  have hsum := hs_recovery r hr (c i) (c j) 0 (μ i) (μ j)
  have hzero : (∑ t : ZMod n, hs (mat (c i) (μ i) t) (mat (c j) (μ j) 0)) = 0 :=
    Finset.sum_eq_zero (fun t _ => hz t)
  exact (mul_eq_zero.mp (hsum.symm.trans hzero)).resolve_left
    (Nat.cast_ne_zero.mpr (NeZero.ne n))

theorem orthogonal_iff (hn : Odd n) (c : Fin (m n) → ZMod n)
    (μ : Fin (m n) → ZMod n → ℂ) (hμ : ∀ i, Admissible (μ i)) :
    PairwiseHS (family c μ) ↔
      ∀ i j, i < j → scalar (q n) (c i) (c j) (μ i) (μ j) = 0 := by
  have hq := two_mul_q hn
  constructor
  · intro H i j hij
    exact scalar_of_pairwise (q n) hq c μ H hij.ne
  · intro H p z hpz
    rcases p with ⟨i,t⟩
    rcases z with ⟨j,u⟩
    change hs (mat (c i) (μ i) t) (mat (c j) (μ j) u) = 0
    rcases lt_trichotomy i j with hij | hij | hji
    · rw [hs_factor (q n) hq, H i j hij, zero_mul]
    · subst j
      have htu : t ≠ u := fun h => hpz (by rw [h])
      rw [hs_same_orbit (q n) hq _ _ _ _ (hμ i), if_neg htu]
    · rw [hs_factor (q n) hq, scalar_conj (q n) (c j) (c i) (μ j) (μ i),
        H j i hji, star_zero, zero_mul]

theorem reduction_gram (hn : Odd n) (c : Fin (m n) → ZMod n)
    (μ : Fin (m n) → ZMod n → ℂ) (hμ : ∀ i, Admissible (μ i))
    (hE : ∀ i j, i < j → scalar (q n) (c i) (c j) (μ i) (μ j) = 0)
    (p z : Fin (m n) × ZMod n) :
    hs (family c μ p) (family c μ z) = if p = z then (n : ℂ) else 0 := by
  classical
  by_cases h : p = z
  · subst z
    simpa only [family, if_pos rfl] using
      (hs_same_orbit (q n) (two_mul_q hn) (c p.1) p.2 p.2 (μ p.1) (hμ p.1))
  · rw [if_neg h]
    exact (orthogonal_iff hn c μ hμ).2 hE h

end SymmetricUnitaryReduction
