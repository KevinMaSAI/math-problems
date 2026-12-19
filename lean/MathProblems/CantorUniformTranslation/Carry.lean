import MathProblems.CantorPalindrome.Reconstruction

/-! # Actual carries for ternary expansions

Each carry is the integer part of the sum of the two remaining tails.
Only the translation stream is required to have tails strictly below one.
The Cantor stream may include an ambiguity-resolving tail of all twos.
-/

namespace CantorUniformTranslation

open CantorPalindrome
noncomputable section

/-- At cut `n`, the two tails retain the place values of a new fractional stream. -/
def tailSum (u a : TernaryWord) (n : ℕ) : ℝ :=
  Real.ofDigits (fun i => u (i+n)) + Real.ofDigits (fun i => a (i+n))

theorem tailSum_nonneg (u a : TernaryWord) (n : ℕ) :
    0 ≤ tailSum u a n :=
  add_nonneg (Real.ofDigits_nonneg _) (Real.ofDigits_nonneg _)

theorem tailSum_lt_two (u a : TernaryWord)
    (hu : ∀ n, Real.ofDigits (fun i => u (i+n)) < 1) (n : ℕ) :
    tailSum u a n < 2 :=
  by simpa [tailSum, one_add_one_eq_two] using
    add_lt_add_of_lt_of_le (hu n) (Real.ofDigits_le_one (fun i => a (i+n)))

/-- The actual incoming carry is the floor of the sum of the remaining tails. -/
def actualCarry (u a : TernaryWord)
    (hu : ∀ n, Real.ofDigits (fun i => u (i+n)) < 1) (n : ℕ) : Fin 2 :=
  ⟨⌊tailSum u a n⌋₊, (Nat.floor_lt (tailSum_nonneg u a n)).2 (by
    exact_mod_cast tailSum_lt_two u a hu n)⟩

theorem actualCarry_eq_floor (u a : TernaryWord)
    (hu : ∀ n, Real.ofDigits (fun i => u (i+n)) < 1) (n : ℕ) :
    ((actualCarry u a hu n).val : ℤ) = ⌊tailSum u a n⌋ :=
  Int.natCast_floor_eq_floor (tailSum_nonneg u a n)

private theorem sum_scaled_floor (u a : TernaryWord) (n : ℕ) :
    ⌊(3 : ℝ)^n * (Real.ofDigits u + Real.ofDigits a)⌋ =
      (prefixValue u n : ℤ) + (prefixValue a n : ℤ) + ⌊tailSum u a n⌋ := by
  have he : (3 : ℝ)^n * (Real.ofDigits u + Real.ofDigits a) =
      tailSum u a n + (↑(prefixValue u n + prefixValue a n) : ℝ) := by
    rw [mul_add, scaled_ofDigits, scaled_ofDigits]
    unfold tailSum
    push_cast
    ring
  rw [he, Int.floor_add_natCast, Int.natCast_add]
  omega

/-- The exact floor of the rescaled real sum also reads its canonical output
prefix, with the integral part of the original sum restored. -/
private theorem canonical_scaled_floor (z : ℝ) (n : ℕ) :
    ⌊(3 : ℝ)^n * z⌋ = (prefixValue (ternaryDigits z) n : ℤ) + 3^n * ⌊z⌋ := by
  have hf : Int.fract z ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have he : (3 : ℝ)^n * z =
      (3 : ℝ)^n * Int.fract z + (↑((3 : ℤ)^n * ⌊z⌋) : ℝ) := by
    push_cast
    unfold Int.fract
    ring
  rw [he, Int.floor_add_intCast,
    ← Int.natCast_floor_eq_floor (mul_nonneg (by positivity) (Int.fract_nonneg _)),
    ← prefixValue_digits hf n]
  rfl

/-- All columns use the actual canonical digits of the translated point.
There is no choice of output expansion or exception for a Cantor endpoint. -/
theorem actualCarry_column (u a : TernaryWord)
    (hu : ∀ n, Real.ofDigits (fun i => u (i+n)) < 1)
    (ha : ∀ i, a i ≠ 1) (n : ℕ) :
    Column (u n) (a n) (ternaryDigits (Real.ofDigits u + Real.ofDigits a) n)
      (actualCarry u a hu n) (actualCarry u a hu (n+1)) := by
  let z := Real.ofDigits u + Real.ofDigits a
  have h (j : ℕ) : (prefixValue u j : ℤ) + (prefixValue a j : ℤ) +
      ((actualCarry u a hu j).val : ℤ) =
      (prefixValue (ternaryDigits z) j : ℤ) + 3^j * ⌊z⌋ := by
    rw [actualCarry_eq_floor, ← sum_scaled_floor, canonical_scaled_floor z]
  have hn := h n
  have hn' := h (n+1)
  simp only [prefixValue, Int.natCast_add, Int.natCast_mul, Nat.cast_ofNat, pow_succ'] at hn'
  refine ⟨ha n, ?_⟩
  have hcol : ((a n).val : ℤ) + ((u n).val : ℤ) +
      ((actualCarry u a hu (n+1)).val : ℤ) =
      ((ternaryDigits z n).val : ℤ) + 3 * ((actualCarry u a hu n).val : ℤ) := by
    rw [mul_assoc] at hn'
    omega
  exact_mod_cast hcol

end

end CantorUniformTranslation
