import MathProblems.SymmetricUnitaryReduction.Basic

open scoped BigOperators
namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

/-- Passing from the trace to coordinates fixes the linear-first convention. -/
theorem hs_entries (A B : Mat n) :
    hs A B = ∑ a, ∑ b, A a b * star (B a b) := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The sum/difference change of variables only needs two to be invertible. -/
def sumDiffEquiv (r : ZMod n) (hr : 2 * r = 1) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun p := (p.1 + p.2, p.2 - p.1)
  invFun p := (r * (p.1 - p.2), r * (p.1 + p.2))
  left_inv p := by
    rcases p with ⟨a,b⟩
    apply Prod.ext
    · change r * (a + b - (b - a)) = a
      calc
        _ = (2 * r) * a := by ring
        _ = a := by rw [hr, one_mul]
    · change r * (a + b + (b - a)) = b
      calc
        _ = (2 * r) * b := by ring
        _ = b := by rw [hr, one_mul]
  right_inv p := by
    rcases p with ⟨s,d⟩
    apply Prod.ext
    · change r * (s - d) + r * (s + d) = s
      calc
        _ = (2 * r) * s := by ring
        _ = s := by rw [hr, one_mul]
    · change r * (s + d) - r * (s - d) = d
      calc
        _ = (2 * r) * d := by ring
        _ = d := by rw [hr, one_mul]

theorem square_sumDiff (r a b : ZMod n) (hr : 2 * r = 1) :
    a ^ 2 + b ^ 2 = r * ((a + b) ^ 2 + (b - a) ^ 2) := by
  symm
  calc
    _ = (2 * r) * (a ^ 2 + b ^ 2) := by ring
    _ = _ := by rw [hr, one_mul]

theorem hs_factor (r : ZMod n) (hr : 2 * r = 1) (c c' t u : ZMod n)
    (μ ν : ZMod n → ℂ) :
    hs (mat c μ t) (mat c' ν u) =
      scalar r c c' μ ν * ∑ s : ZMod n, chi ((t - u) * s + (c - c') * r * s ^ 2) := by
  classical
  let f : ZMod n × ZMod n → ℂ := fun p =>
    mat c μ t p.1 p.2 * star (mat c' ν u p.1 p.2)
  let g : ZMod n × ZMod n → ℂ := fun p =>
    (chi ((c - c') * r * p.2 ^ 2) * coeff μ p.2 * star (coeff ν p.2)) *
      chi ((t - u) * p.1 + (c - c') * r * p.1 ^ 2)
  calc
    _ = ∑ p, f p := by rw [hs_entries, Fintype.sum_prod_type]
    _ = ∑ p, g p := by
      apply Fintype.sum_equiv (sumDiffEquiv r hr) f g
      rintro ⟨a, b⟩
      let s := a + b
      let d := b - a
      let x := a ^ 2 + b ^ 2
      change (chi (t*s) * chi (c*x) * coeff μ d) *
        star (chi (u*s) * chi (c'*x) * coeff ν d) =
        (chi ((c-c')*r*d^2) * coeff μ d * star (coeff ν d)) *
          chi ((t-u)*s + (c-c')*r*s^2)
      simp only [star_mul, ← chi_neg]
      have hx : x = r * (s^2+d^2) := square_sumDiff r a b hr
      have hp : t*s + -(u*s) = (t-u)*s := by ring
      have hq : c*x + -(c'*x) = (c-c')*r*s^2 + (c-c')*r*d^2 := by rw [hx]; ring
      calc
        _ = (chi (t*s) * chi (-(u*s))) * (chi (c*x) * chi (-(c'*x))) *
              (coeff μ d * star (coeff ν d)) := by ring
        _ = _ := by
          rw [← chi_add, ← chi_add, hp, hq, chi_add ((c-c')*r*s^2), chi_add ((t-u)*s)]
          ring
    _ = _ := by
      rw [Fintype.sum_prod_type, scalar, Finset.sum_mul]
      simp only [g, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Averaging over one modulation recovers the scalar cross-orbit entry. -/
theorem hs_recovery (r : ZMod n) (hr : 2 * r = 1) (c c' u : ZMod n)
    (μ ν : ZMod n → ℂ) :
    (∑ t : ZMod n, hs (mat c μ t) (mat c' ν u)) = (n : ℂ) * scalar r c c' μ ν := by
  classical
  simp_rw [hs_factor r hr]
  rw [← Finset.mul_sum]
  suffices H : (∑ t : ZMod n, ∑ s : ZMod n,
      chi ((t - u) * s + (c - c') * r * s ^ 2)) = (n : ℂ) by rw [H, mul_comm]
  rw [Finset.sum_comm]
  have hinner (s : ZMod n) :
      (∑ t : ZMod n, chi ((t - u) * s + (c - c') * r * s ^ 2)) =
        (if s = 0 then (n : ℂ) else 0) := by
    calc
      _ = ∑ t : ZMod n, chi (s * t + (c-c')*r*s^2) := by
        apply Fintype.sum_equiv (Equiv.addRight (-u))
        intro t
        change _ = chi (s * (t + -u) + (c-c')*r*s^2)
        congr 1
        ring
      _ = _ := by
        simp_rw [chi_add]
        rw [← Finset.sum_mul, sum_chi]
        split_ifs with h <;> simp [h]
  simp_rw [hinner]
  simp

theorem scalar_conj (r c c' : ZMod n) (μ ν : ZMod n → ℂ) :
    scalar r c' c ν μ = star (scalar r c c' μ ν) := by
  rw [scalar, scalar, star_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [star_mul, star_mul, star_star, ← chi_neg]
  rw [show -((c-c')*r*d^2) = (c'-c)*r*d^2 by ring]
  ring

end SymmetricUnitaryReduction
