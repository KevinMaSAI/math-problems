import Mathlib.NumberTheory.Real.Irrational
import MathProblems.CantorUniformTranslation.Period
import MathProblems.CantorUniformTranslation.Carry
import MathProblems.CantorUniformTranslation.Certificate

/-! A single explicit rational shift for every point of the middle-third Cantor set. -/

noncomputable section

namespace CantorUniformTranslation

open CantorPalindrome

private theorem parity_exclusions (x : ℝ) (hx : x ∈ cantorSet) (s : ℕ) :
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 124 ∧
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 147 := by
  rw [cantorSet_eq_zero_two_ofDigits] at hx
  obtain ⟨a, ha, hax⟩ := hx
  have hu (n : ℕ) : Real.ofDigits (fun i => periodicWord (i + n)) < 1 := by
    obtain ⟨k, hk⟩ := periodicWord_has_ne_two n
    exact ofDigits_lt_one_of_ne_two _ k hk
  have hc (i : ℕ) :
      Column (periodicWord i) (a i) (ternaryDigits (x + (translation : ℝ)) i)
        (actualCarry periodicWord a hu i) (actualCarry periodicWord a hu (i + 1)) := by
    simpa only [ofDigits_periodicWord, hax, add_comm (translation : ℝ) x] using
      actualCarry_column periodicWord a hu ha i
  constructor
  · intro hp
    have h := evenAccept_of_palindrome hc (show
      PalindromeAt (ternaryDigits (x + (translation : ℝ))) s (2 * 62) from hp)
    rw [even124_every_start s] at h
    contradiction
  · intro hp
    have h := oddAccept_of_palindrome hc (show
      PalindromeAt (ternaryDigits (x + (translation : ℝ))) s (2 * 73 + 1) from hp)
    rw [odd147_every_start s] at h
    contradiction

/-- The even test excludes 124 digits, at every starting position. -/
theorem no_even_124_all (x : ℝ) (hx : x ∈ cantorSet) (s : ℕ) :
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 124 :=
  (parity_exclusions x hx s).1

/-- The odd test excludes 147 digits, at every starting position. -/
theorem no_odd_147_all (x : ℝ) (hx : x ∈ cantorSet) (s : ℕ) :
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 147 :=
  (parity_exclusions x hx s).2

private theorem trim_same_parity {w : TernaryWord} {s m k : ℕ}
    (h : PalindromeAt w s (m + 2 * k)) : PalindromeAt w (s + k) m := by
  induction k generalizing s with
  | zero => simpa using h
  | succ k ih =>
      have ht := palindrome_trim h (by omega)
      have hlen : m + 2 * (k + 1) - 2 = m + 2 * k := by omega
      rw [hlen] at ht
      have hh := ih ht
      rwa [show s + 1 + k = s + (k + 1) by omega] at hh

/-- The canonical expansion obeys the bound even at rational Cantor points. -/
theorem explicit_uniform_cap_145_all (x : ℝ) (hx : x ∈ cantorSet) :
    PalindromeBound (ternaryDigits (x + (translation : ℝ))) 145 := by
  apply palindromeBound_of_local
  intro s
  refine ⟨?_, no_odd_147_all x hx s⟩
  intro hp
  exact no_even_124_all x hx (s + 11) (trim_same_parity (m := 124) (k := 11) hp)

theorem no_even_124 (x : ℝ) (hx : x ∈ cantorSet) (_hirr : Irrational x) (s : ℕ) :
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 124 :=
  no_even_124_all x hx s

theorem no_odd_147 (x : ℝ) (hx : x ∈ cantorSet) (_hirr : Irrational x) (s : ℕ) :
    ¬ PalindromeAt (ternaryDigits (x + (translation : ℝ))) s 147 :=
  no_odd_147_all x hx s

/-- The explicit rational translation in the manuscript works for all irrational inputs. -/
theorem explicit_uniform_cap_145 (x : ℝ) (hx : x ∈ cantorSet) (_hirr : Irrational x) :
    PalindromeBound (ternaryDigits (x + (translation : ℝ))) 145 :=
  explicit_uniform_cap_145_all x hx

/-- A single rational translation works uniformly, independent of the Cantor input. -/
theorem exists_uniform_rational_translation :
    ∃ τ : ℚ, ∀ x : ℝ, x ∈ cantorSet → Irrational x →
      PalindromeBound (ternaryDigits (x + (τ : ℝ))) 145 :=
  ⟨translation, explicit_uniform_cap_145⟩

end CantorUniformTranslation
