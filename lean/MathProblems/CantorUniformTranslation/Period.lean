import MathProblems.CantorPalindrome.Reconstruction

/-! The exact period and value of the explicit uniform Cantor translation. -/

namespace CantorUniformTranslation

open CantorPalindrome

/-- The two rows of ternary digits from the manuscript, in reading order. -/
def periodDigits : Array Digit := #[
  2, 1, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 2, 1, 1, 2,
  0, 0, 1, 1, 2, 2, 0, 2, 1, 2, 0, 1, 2, 0, 2, 2, 2, 1,
  2, 0, 1, 2, 2, 0, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 2, 1,
  1, 1, 2, 0, 0, 2, 2, 1, 0, 2, 1, 1, 0, 2, 1, 1, 1, 0,
  2, 0, 1, 1, 2, 0, 2, 0, 2, 2, 2, 2, 0, 1, 0, 1, 2, 1,
  2, 2, 1, 1, 2, 2, 2, 0, 2, 0, 2, 0, 2, 2, 1, 1, 2, 1,
  2, 0, 2, 1, 2, 1, 1, 0, 2, 0, 0, 2, 1, 0, 0, 2, 2, 0,
  2, 1, 2, 0, 2, 0, 2, 0, 2, 2, 2, 1, 1, 0, 0, 0]

@[simp] theorem periodDigits_size : periodDigits.size = 142 := by decide +kernel

def period (i : Fin 142) : Digit :=
  periodDigits[i.val]'(periodDigits_size.symm ▸ i.isLt)

/-- The infinite sequence obtained by repeating the displayed period. -/
def periodicWord (i : ℕ) : Digit :=
  period ⟨i % 142, Nat.mod_lt _ (by decide)⟩

theorem periodicWord_periodic (i : ℕ) : periodicWord (i+142) = periodicWord i := by
  unfold periodicWord
  congr 1
  exact Fin.ext (Nat.add_mod_right i 142)

theorem periodicWord_has_ne_two (i : ℕ) : ∃ k, periodicWord (k+i) ≠ 2 := by
  let k := 142 - i%142 + 1
  refine ⟨k, ?_⟩
  have hk : (k+i)%142 = 1 := by dsimp [k]; omega
  have he : periodicWord (k+i) = period 1 := by
    unfold periodicWord
    exact congrArg period (Fin.ext hk)
  rw [he]
  decide +kernel

/-- The base-three integer represented by one full period. -/
def periodValue : ℕ := prefixValue periodicWord 142

theorem periodValue_eq :
    periodValue = 46446416304718183008954950105083493656036460588247192655480952076186 := by
  decide +kernel

theorem periodDenominator_eq :
    (3 : ℕ)^142 - 1 =
      56392087339601733413306017749077372989860250021295987473736382457208 := by
  decide +kernel

def translation : ℚ := (periodValue : ℚ) / (3^142 - 1)

theorem translation_reduced :
    translation =
    (23223208152359091504477475052541746828018230294123596327740476038093 : ℚ) /
      28196043669800866706653008874538686494930125010647993736868191228604 := by
  decide +kernel

theorem translation_pos : 0 < translation := by
  rw [translation_reduced]
  positivity

theorem translation_lt_one : translation < 1 := by
  rw [translation_reduced]
  norm_num

theorem ofDigits_periodicWord : Real.ofDigits periodicWord = (translation : ℝ) := by
  have he : (fun i => periodicWord (i+142)) = periodicWord := funext periodicWord_periodic
  have h := scaled_ofDigits periodicWord 142
  rw [he] at h
  have hden : (3 : ℝ)^142 - 1 ≠ 0 := by norm_num
  unfold translation periodValue
  push_cast
  apply (eq_div_iff hden).mpr
  rw [mul_sub, mul_one, mul_comm (Real.ofDigits periodicWord), h, add_sub_cancel_right]

theorem ternaryDigits_translation : ternaryDigits (translation : ℝ) = periodicWord := by
  have hunit : Int.fract (translation : ℝ) = (translation : ℝ) := by
    apply Int.fract_eq_self.mpr
    exact ⟨by exact_mod_cast translation_pos.le, by exact_mod_cast translation_lt_one⟩
  unfold ternaryDigits
  rw [hunit, ← ofDigits_periodicWord]
  exact digits_ofDigits periodicWord periodicWord_has_ne_two

end CantorUniformTranslation
