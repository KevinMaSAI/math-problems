import MathProblems.SymmetricUnitaryFive.Parameters
import MathProblems.SymmetricUnitaryFive.ExactArithmetic

namespace SymmetricUnitaryFive

open scoped BigOperators

abbrev MatrixFive := Matrix (Fin 5) (Fin 5) ℂ

/-- An ordinary natural-number representative of cyclic subtraction in Z/5Z. -/
def cyclicDiff (a b : Fin 5) : ℕ := (b.val + 5 - a.val) % 5

/-- The paper's shift and seed indices, ordered by seed and then shift. -/
def orbitIndex (i : Fin 15) : Fin 3 × Fin 5 :=
  (⟨i.val / 5, by omega⟩, ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩)

theorem orbitIndex_injective : Function.Injective orbitIndex := by
  intro i j h
  apply Fin.ext
  have h₁ := congrArg (fun p : Fin 3 × Fin 5 => p.1.val) h
  have h₂ := congrArg (fun p : Fin 3 × Fin 5 => p.2.val) h
  change i.val / 5 = j.val / 5 at h₁
  change i.val % 5 = j.val % 5 at h₂
  omega

theorem orbitIndex_surjective : Function.Surjective orbitIndex := by
  rintro ⟨r, t⟩
  refine ⟨⟨r.val * 5 + t.val, by omega⟩, ?_⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [orbitIndex] <;> omega

/-- A fixed five-term sum, also used over the executable coefficient representation. -/
def sumFive {α : Type*} [Add α] (f : Fin 5 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4

theorem sumFive_eq_sum {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    sumFive f = ∑ i, f i := by
  simp [sumFive, Fin.sum_univ_succ, add_assoc] <;> ac_rfl

/-- The specified spectral vector multiplied by 44 to clear denominators. -/
def spectralNumerator {α : Type*} (constant : ℤ → α) (w μ : α)
    (second : Bool) (j : Fin 5) : α :=
  if j = 0 then constant 44
  else if (j = 1 ∨ j = 4) then (if second then μ else w)
  else (if second then w else μ)

/-- Shared formula for 220 times a shifted seed entry, before evaluation. -/
def entryNumerator {α : Type*} [Add α] [Sub α] [Mul α]
    (constant : ℤ → α) (powW : ℕ → α) (μ v : α)
    (r : Fin 3) (t a b : Fin 5) : α :=
  powW (t.val * (a.val + b.val)) *
    (if r = 0 then
       (if a = b then constant 220 else constant 0) + (v - constant 44)
     else
       powW ((if r = 1 then 2 else 3) * (a.val ^ 2 + b.val ^ 2)) *
         sumFive (fun j =>
           spectralNumerator constant (powW 1 * constant 44) μ (decide (r ≠ 1)) j *
             powW (j.val * cyclicDiff a b)))

noncomputable section

/-- The numerators, with the exact rational coefficients in the source paper. -/
def muNumerator : ℂ :=
  -12 - 5 * omega + 12 * omega ^ 2 + 14 * omega ^ 3 +
    S * (8 + 7 * omega - 8 * omega ^ 2 - 2 * omega ^ 3)

def vNumerator : ℂ :=
  -24 - 21 * omega - 9 * omega ^ 2 - 27 * omega ^ 3 +
    S * (16 + 25 * omega + 17 * omega ^ 2 + 7 * omega ^ 3)

def muValue : ℂ := muNumerator / 44
def vValue : ℂ := vNumerator / 44

/-- The paper's complex spectral vectors, without denominator clearing. -/
def spectrum (second : Bool) (j : Fin 5) : ℂ :=
  if j = 0 then 1
  else if (j = 1 ∨ j = 4) then (if second then muValue else omega)
  else (if second then omega else muValue)

/-- The exact complex Fourier coefficient in the paper. -/
def fourierCoefficient (second : Bool) (d : ℕ) : ℂ :=
  (∑ j : Fin 5, spectrum second j * omega ^ (j.val * d)) / 5

/-- The paper's three seeds; the third uses the permuted spectrum. -/
def seed (r : Fin 3) (a b : Fin 5) : ℂ :=
  if r = 0 then
    (if a = b then 1 else 0) + (vValue - 1) / 5
  else
    omega ^ ((if r = 1 then 2 else 3) * (a.val ^ 2 + b.val ^ 2)) *
      fourierCoefficient (decide (r ≠ 1)) (cyclicDiff a b)

/-- The literal complex construction of the fifteen matrices. -/
def explicitMatrices (i : Fin 15) : MatrixFive :=
  fun a b => omega ^ ((orbitIndex i).2.val * (a.val + b.val)) *
    seed (orbitIndex i).1 a b

def complexNumerator (i : Fin 15) (a b : Fin 5) : ℂ :=
  entryNumerator (fun n => (n : ℂ)) (omega ^ ·) muNumerator vNumerator
    (orbitIndex i).1 (orbitIndex i).2 a b

theorem complexNumerator_eq (i : Fin 15) (a b : Fin 5) :
    complexNumerator i a b = 220 * explicitMatrices i a b := by
  unfold complexNumerator entryNumerator explicitMatrices seed
  split_ifs with h₀ h₁ h₂
  all_goals
    simp [vValue, fourierCoefficient, ← sumFive_eq_sum, sumFive,
      spectralNumerator, spectrum, muValue, *]; ring

end

namespace Exact

/-- A monomial at the cyclic exponent n modulo five. -/
def powerW (n : ℕ) : Elt :=
  let k := n % 5
  ⟨⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0,
     if k = 2 then 1 else 0, if k = 3 then 1 else 0, if k = 4 then 1 else 0⟩,
    ⟨0, 0, 0, 0, 0⟩⟩

def muInt : Elt := ⟨⟨-12, -5, 12, 14, 0⟩, ⟨8, 7, -8, -2, 0⟩⟩
def vInt : Elt := ⟨⟨-24, -21, -9, -27, 0⟩, ⟨16, 25, 17, 7, 0⟩⟩

def numerator (i : Fin 15) (a b : Fin 5) : Elt :=
  entryNumerator ofInt powerW muInt vInt (orbitIndex i).1 (orbitIndex i).2 a b

end Exact
end SymmetricUnitaryFive
