import MathProblems.SymmetricUnitaryReduction.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Nat.Even

namespace SymmetricUnitaryReduction

/-- Number of independent nonzero index pairs in an odd cyclic index set. -/
def h (n : ℕ) : ℕ := (n-1)/2

/-- The number of phase parameters after normalization. -/
theorem phase_count {n : ℕ} (hn : Odd n) :
    m n * h n = (n^2 - 1)/4 := by
  obtain ⟨k, hk⟩ := hn
  have hm : m n = k+1 := by unfold m; omega
  have hh : h n = k := by unfold h; omega
  have hp : n^2 = 4*((k+1)*k) + 1 := by rw [hk]; ring
  rw [hm, hh, hp]
  omega

/-- Each off-diagonal complex equation represents two real equations. -/
theorem equation_count {n : ℕ} (hn : Odd n) :
    2 * (m n).choose 2 = m n * h n := by
  obtain ⟨k, hk⟩ := hn
  have hm : m n = k+1 := by unfold m; omega
  have hh : h n = k := by unfold h; omega
  have he : Even ((k+1)*k) := by
    rw [Nat.even_mul, Nat.even_iff, Nat.even_iff]
    omega
  obtain ⟨p, hp⟩ := he
  rw [Nat.choose_two_right, hm, hh, show k+1-1 = k by omega, hp]
  omega

theorem zero_iff_re_im (z : ℂ) : z = 0 ↔ z.re = 0 ∧ z.im = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hi⟩
    exact Complex.ext hr hi

theorem scalar_system_iff_real {n : ℕ} [NeZero n] (r : ZMod n)
    (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ) :
    (∀ i j, i < j → scalar r (c i) (c j) (μ i) (μ j) = 0) ↔
      ∀ i j, i < j →
        (scalar r (c i) (c j) (μ i) (μ j)).re = 0 ∧
        (scalar r (c i) (c j) (μ i) (μ j)).im = 0 := by
  exact ⟨fun H i j hij => (zero_iff_re_im _).1 (H i j hij),
    fun H i j hij => (zero_iff_re_im _).2 (H i j hij)⟩

end SymmetricUnitaryReduction
