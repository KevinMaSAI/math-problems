import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SymmetricUnitaryReduction

variable {n : ℕ} [NeZero n]

abbrev Mat (n : ℕ) := Matrix (ZMod n) (ZMod n) ℂ

def m (n : ℕ) : ℕ := (n + 1) / 2

def q (n : ℕ) : ZMod n := (m n : ZMod n)

theorem two_mul_q (hn : Odd n) : 2 * q n = 1 := by
  rcases hn with ⟨k, hk⟩
  have h : 2 * m n = n + 1 := by unfold m; omega
  calc
    2 * q n = ((2 * m n : ℕ) : ZMod n) := by simp [q]
    _ = 1 := by rw [h, Nat.cast_add, ZMod.natCast_self]; simp

noncomputable def chi (x : ZMod n) : ℂ := ZMod.stdAddChar x

@[simp] theorem chi_zero : chi (0 : ZMod n) = 1 :=
  AddChar.map_zero_eq_one _

theorem chi_add (x y : ZMod n) : chi (x + y) = chi x * chi y :=
  AddChar.map_add_eq_mul _ _ _

@[simp] theorem norm_chi (x : ZMod n) : ‖chi x‖ = 1 := by
  rw [chi, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem mul_star_of_norm_one {x : ℂ} (hx : ‖x‖ = 1) : x * star x = 1 := by
  change x * (starRingEnd ℂ) x = 1
  rw [Complex.mul_conj', hx]
  norm_num

theorem chi_neg (x : ZMod n) : chi (-x) = star (chi x) := by
  have h : chi x * chi (-x) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : chi x ≠ 0 := by intro hx; simpa [hx] using norm_chi x
  exact mul_left_cancel₀ hne (h.trans (mul_star_of_norm_one (norm_chi x)).symm)

theorem sum_chi (a : ZMod n) : (∑ s : ZMod n, chi (a * s)) = if a = 0 then (n : ℂ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, ZMod.card]
  · rw [if_neg ha]
    have hne : chi a ≠ 1 := by
      intro h
      apply ha
      exact ZMod.injective_stdAddChar (h.trans (chi_zero (n := n)).symm)
    let ψ : AddChar (ZMod n) ℂ := (ZMod.stdAddChar (N := n)).mulShift a
    have hψ : ψ ≠ 0 := by
      intro he
      apply hne
      have hv := DFunLike.congr_fun he (1 : ZMod n)
      simpa [ψ, chi, AddChar.mulShift_apply] using hv
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hψ

def Admissible (μ : ZMod n → ℂ) : Prop :=
  (∀ l, ‖μ l‖ = 1) ∧ ∀ l, μ (-l) = μ l

noncomputable def coeff (μ : ZMod n → ℂ) (d : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ l : ZMod n, μ l * chi (l * d)

noncomputable def circ (μ : ZMod n → ℂ) : Mat n :=
  fun a b => coeff μ (b - a)

noncomputable def mat (c : ZMod n) (μ : ZMod n → ℂ) (t : ZMod n) : Mat n :=
  fun a b => chi (t * (a + b)) * chi (c * (a ^ 2 + b ^ 2)) * coeff μ (b - a)

noncomputable def scalar (q c c' : ZMod n) (μ ν : ZMod n → ℂ) : ℂ :=
  ∑ d : ZMod n, chi ((c - c') * q * d ^ 2) * coeff μ d * star (coeff ν d)

noncomputable def hs (A B : Mat n) : ℂ :=
  Matrix.trace (A * B.conjTranspose)

noncomputable def family (c : Fin (m n) → ZMod n) (μ : Fin (m n) → ZMod n → ℂ)
    (p : Fin (m n) × ZMod n) : Mat n := mat (c p.1) (μ p.1) p.2

def PairwiseHS {ι : Type*} (M : ι → Mat n) : Prop :=
  Pairwise (fun i j => hs (M i) (M j) = 0)

end SymmetricUnitaryReduction
