import MathProblems.SymmetricUnitaryReduction.EvenFunctions
import MathProblems.SymmetricUnitaryReduction.Orthogonality

open scoped BigOperators

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

/-- The even chirped coefficient, regarded as a vector in the even function space. -/
noncomputable def rho (q c : ZMod n) (μ : ZMod n → ℂ) (hμ : Admissible μ) :
    evenFunctions n :=
  ⟨fun d => chi (c*q*d^2) * coeff μ d, by
    intro d
    change chi (c*q*(-d)^2) * coeff μ (-d) = chi (c*q*d^2) * coeff μ d
    rw [show (-d)^2 = d^2 by ring, coeff_even μ hμ d]⟩

/-- The reduction scalar is exactly the coordinate Gram pairing of the chirped vectors. -/
theorem scalar_eq_evenPairing (q c e : ZMod n) (μ ν : ZMod n → ℂ)
    (hμ : Admissible μ) (hν : Admissible ν) :
    scalar q c e μ ν = evenPairing (rho q c μ hμ) (rho q e ν hν) := by
  unfold scalar evenPairing
  apply Finset.sum_congr rfl
  intro d _
  change chi ((c-e)*q*d^2) * coeff μ d * star (coeff ν d) =
    (chi (c*q*d^2) * coeff μ d) * star (chi (e*q*d^2) * coeff ν d)
  rw [star_mul, ← chi_neg, show (c-e)*q*d^2 = c*q*d^2 + -(e*q*d^2) by ring,
    chi_add]
  ring

/-- The chirped vectors give an orthonormal (coordinate-pairing) basis
if and only if the reduction scalars vanish off the diagonal. -/
theorem scalar_offdiag_iff_even_basis (hn : Odd n) (q : ZMod n)
    (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (hμ : ∀ i, Admissible (μ i)) :
    (∀ i j, i ≠ j → scalar q (c i) (c j) (μ i) (μ j) = 0) ↔
      ∃ b : Module.Basis (Fin (m n)) ℂ (evenFunctions n),
        (∀ i, b i = rho q (c i) (μ i) (hμ i)) ∧
          ∀ i j, evenPairing (b i) (b j) = if i = j then 1 else 0 := by
  constructor
  · intro h
    let f (i : Fin (m n)) := rho q (c i) (μ i) (hμ i)
    have hg (i j) : evenPairing (f i) (f j) = if i = j then 1 else 0 := by
      rw [show evenPairing (f i) (f j) = scalar q (c i) (c j) (μ i) (μ j) from
        (scalar_eq_evenPairing q (c i) (c j) (μ i) (μ j) (hμ i) (hμ j)).symm]
      by_cases hij : i = j
      · subst j
        simp only [ite_true, scalar, sub_self, zero_mul, chi_zero, one_mul]
        exact coeff_energy (μ i) (hμ i)
      · rw [ite_eq_right hij, h i j hij]
    let b := basisEvenOfGram f (finrank_evenFunctions_odd hn) 1 one_ne_zero hg
    have hb (i : Fin (m n)) : b i = f i := basisEvenOfGram_apply _ _ _ _ _ _
    exact ⟨b, hb, by simpa only [hb] using hg⟩
  · rintro ⟨b, hb, hg⟩ i j hij
    rw [scalar_eq_evenPairing q (c i) (c j) (μ i) (μ j) (hμ i) (hμ j),
      ← hb i, ← hb j, hg, ite_eq_right hij]

/-- Undoing the chirp and taking the unnormalized inverse Fourier sum
recovers the original unit-modulus spectrum. -/
theorem rho_inverse_fourier (q c : ZMod n) (μ : ZMod n → ℂ)
    (hμ : Admissible μ) (l : ZMod n) :
    (∑ d : ZMod n, chi (-(c*q*d^2)) * (rho q c μ hμ).val d * chi (-(l*d))) = μ l := by
  rw [← coeff_inversion μ l]
  apply Finset.sum_congr rfl
  intro d _
  change chi (-(c*q*d^2)) * (chi (c*q*d^2) * coeff μ d) * chi (-(l*d)) = _
  rw [← mul_assoc (chi _), ← chi_add, neg_add_cancel, chi_zero, one_mul]

theorem norm_rho_inverse_fourier (q c : ZMod n) (μ : ZMod n → ℂ)
    (hμ : Admissible μ) (l : ZMod n) :
    ‖∑ d : ZMod n, chi (-(c*q*d^2)) * (rho q c μ hμ).val d * chi (-(l*d))‖ = 1 := by
  rw [rho_inverse_fourier, hμ.1]


/-- Characterization from the constant-modulus inverse transform of the
unchirped even vector. This is a converse as well as a necessary condition. -/
theorem rho_characterization (q c : ZMod n) (f : evenFunctions n) :
    (∃ (μ : ZMod n → ℂ) (hμ : Admissible μ), rho q c μ hμ = f) ↔
      ∀ l : ZMod n,
        ‖∑ d : ZMod n, chi (-(c*q*d^2)) * f.val d * chi (-(l*d))‖ = 1 := by
  constructor
  · rintro ⟨μ, hμ, h⟩ l
    rw [← h]
    exact norm_rho_inverse_fourier q c μ hμ l
  · intro h
    let g (d : ZMod n) := chi (-(c*q*d^2)) * f.val d
    let μ (l : ZMod n) := ∑ d : ZMod n, g d * chi (-(l*d))
    have hc (d : ZMod n) : coeff μ d = g d := coeff_inverse g d
    have hg (d : ZMod n) : g (-d) = g d := by
      change chi (-(c*q*(-d)^2)) * f.val (-d) = chi (-(c*q*d^2)) * f.val d
      rw [show (-d)^2 = d^2 by ring, f.property d]
    have hμ : Admissible μ :=
      ⟨h, (coeff_even_iff μ).1 (fun d => by rw [hc, hc, hg])⟩
    refine ⟨μ, hμ, Subtype.ext ?_⟩
    funext d
    change chi (c*q*d^2) * coeff μ d = f.val d
    rw [hc]
    change chi (c*q*d^2) * (chi (-(c*q*d^2)) * f.val d) = f.val d
    rw [← mul_assoc, ← chi_add, add_neg_cancel, chi_zero, one_mul]

/-- Common chirps cannot yield vanishing off-diagonal scalars at odd orders (n ≥ 3). -/
theorem common_chirp_scalar_obstruction (hn : Odd n) (h3 : 3 ≤ n) (q c : ZMod n)
    (μ : Fin (m n) → ZMod n → ℂ) (hμ : ∀ i, Admissible (μ i)) :
    ¬ (∀ i j, i ≠ j → scalar q c c (μ i) (μ j) = 0) := by
  intro h
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  let f (i : Fin (m n)) : evenFunctions n := ⟨μ i, (hμ i).2⟩
  have hg (i j : Fin (m n)) : evenPairing (f i) (f j) =
      if i = j then (n : ℂ) else 0 := by
    have hparse : scalar q c c (μ i) (μ j) = (n : ℂ)⁻¹ * evenPairing (f i) (f j) := by
      change scalar q c c (μ i) (μ j) = (n : ℂ)⁻¹ * ∑ l, μ i l * star (μ j l)
      simpa only [scalar, sub_self, zero_mul, chi_zero, one_mul] using coeff_parseval (μ i) (μ j)
    have hscalar : scalar q c c (μ i) (μ j) = if i = j then (1 : ℂ) else 0 := by
      by_cases hij : i = j
      · subst j
        simp only [ite_true, scalar, sub_self, zero_mul, chi_zero, one_mul]
        exact coeff_energy (μ i) (hμ i)
      · rw [ite_eq_right hij, h i j hij]
    calc
      evenPairing (f i) (f j) = (n : ℂ) * scalar q c c (μ i) (μ j) := by
        rw [hparse, ← mul_assoc, mul_inv_cancel₀ hnz, one_mul]
      _ = _ := by rw [hscalar, mul_ite, mul_zero, mul_one]
  have he := evenGram_unit_zero_card f (finrank_evenFunctions_odd hn) (fun i => (hμ i).1 0) hg
  unfold m at he
  omega


/-- Pairwise Hilbert--Schmidt orthogonality is equivalent to an orthonormal
basis of even vectors obtained by taking chirped Fourier coefficients. -/
theorem pairwiseHS_iff_even_basis (hn : Odd n)
    (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (hμ : ∀ i, Admissible (μ i)) :
    PairwiseHS (family c μ) ↔
      ∃ b : Module.Basis (Fin (m n)) ℂ (evenFunctions n),
        (∀ i, b i = rho (q n) (c i) (μ i) (hμ i)) ∧
          ∀ i j, evenPairing (b i) (b j) = if i = j then 1 else 0 := by
  rw [← scalar_offdiag_iff_even_basis hn (q n) c μ hμ]
  constructor
  · intro H i j hij
    exact scalar_of_pairwise (q n) (two_mul_q hn) c μ H hij
  · intro H
    exact (orthogonal_iff hn c μ hμ).2 (fun i j hij => H i j hij.ne)

/-- Equal chirps are impossible in a full pairwise orthogonal family of odd order at least three. -/
theorem common_chirp_obstruction (hn : Odd n) (h3 : 3 ≤ n) (c : ZMod n)
    (μ : Fin (m n) → ZMod n → ℂ) (hμ : ∀ i, Admissible (μ i)) :
    ¬ PairwiseHS (family (fun _ => c) μ) := by
  intro H
  apply common_chirp_scalar_obstruction hn h3 (q n) c μ hμ
  intro i j hij
  exact scalar_of_pairwise (q n) (two_mul_q hn) (fun _ => c) μ H hij


/-- The upper-triangular scalar system is exactly the Gram condition
of the associated orthonormal even basis. -/
theorem scalar_lt_iff_even_basis (hn : Odd n)
    (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (hμ : ∀ i, Admissible (μ i)) :
    (∀ i j, i < j → scalar (q n) (c i) (c j) (μ i) (μ j) = 0) ↔
      ∃ b : Module.Basis (Fin (m n)) ℂ (evenFunctions n),
        (∀ i, b i = rho (q n) (c i) (μ i) (hμ i)) ∧
          ∀ i j, evenPairing (b i) (b j) = if i = j then 1 else 0 :=
  (orthogonal_iff hn c μ hμ).symm.trans (pairwiseHS_iff_even_basis hn c μ hμ)

/-- A family of equal chirps, presented by an arbitrary chirp parameter function,
cannot satisfy pairwise orthogonality. -/
theorem all_chirps_equal_obstruction (hn : Odd n) (h3 : 3 ≤ n)
    (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (hμ : ∀ i, Admissible (μ i)) (h : ∃ r, ∀ i, c i = r) :
    ¬ PairwiseHS (family c μ) := by
  obtain ⟨r, hr⟩ := h
  have he : c = fun _ => r := funext hr
  rw [he]
  exact common_chirp_obstruction hn h3 r μ hμ

end SymmetricUnitaryReduction
