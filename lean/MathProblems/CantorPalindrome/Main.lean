import MathProblems.CantorPalindrome.PathSoundness
import MathProblems.CantorPalindrome.AutomatonPath
import MathProblems.CantorPalindrome.FiniteInvariant
import MathProblems.CantorPalindrome.Reconstruction
import MathProblems.CantorPalindrome.RationalDigits
import MathProblems.CantorPalindrome.Sharpness

/-!
# Optimal universal palindrome bound for Cantor translations

The Cantor point may depend on the translation. This is not the separate statement
asserting that a single translation works for every Cantor point.
-/

noncomputable section
namespace CantorPalindrome

theorem universal_cap_four : UniversalCap 4 := by
  intro τ
  obtain ⟨p, a, y, hp, hstep⟩ := exists_automaton_path_four (ternaryDigits τ) reachable_nonempty_four
  have hy := path_palindromeBound 4 (ternaryDigits τ) a y p hp hstep
  obtain ⟨hx, he⟩ := reconstruct τ a y (fun i => (p i).1) (fun i => (hstep i).1) hy
  exact ⟨Real.ofDigits a, hx, by simpa only [he] using hy⟩

theorem rational_witness_cap_four (τ : ℚ) :
    ∃ x : ℚ, (x : ℝ) ∈ cantorSet ∧
      PalindromeBound (ternaryDigits ((x : ℝ) + (τ : ℝ))) 4 := by
  obtain ⟨p, a, y, hp, hstep, hper⟩ :=
    exists_periodic_automaton_path_four (ternaryDigits (τ : ℝ)) reachable_nonempty_four
      (rational_ternaryDigits_eventuallyPeriodic τ)
  have hy := path_palindromeBound 4 (ternaryDigits (τ : ℝ)) a y p hp hstep
  obtain ⟨hx, he⟩ := reconstruct (τ : ℝ) a y (fun i => (p i).1) (fun i => (hstep i).1) hy
  obtain ⟨x, hxr⟩ := exists_rat_of_eventuallyPeriodic a hper
  exact ⟨x, hxr.symm ▸ hx, by simpa only [hxr, he] using hy⟩

theorem universal_cap_iff (k : ℕ) : UniversalCap k ↔ 4 ≤ k := by
  constructor
  · intro hu
    obtain ⟨x, hx, hb⟩ := hu (1 / (3 : ℝ)^13)
    obtain ⟨s, L, hL, _, hpal⟩ := sharp_obstruction x hx
    have := hb s L hpal
    omega
  · intro hk τ
    obtain ⟨x, hx, hb⟩ := universal_cap_four τ
    exact ⟨x, hx, fun s L h => (hb s L h).trans hk⟩

theorem not_universal_cap_below_four {k : ℕ} (hk : k < 4) : ¬ UniversalCap k :=
  fun h => (Nat.not_le_of_lt hk) ((universal_cap_iff k).mp h)

theorem sharp_palindrome_cap : IsLeast {k : ℕ | UniversalCap k} 4 :=
  ⟨universal_cap_four, fun _ hk => (universal_cap_iff _).mp hk⟩

end CantorPalindrome
