import Mathlib.Topology.Instances.CantorSet
import Lean.Elab.Tactic.Omega

/-! Definitions and combinatorial reduction for the Cantor translation theorem. -/

noncomputable section
namespace CantorPalindrome

abbrev Digit := Fin 3
abbrev TernaryWord := ℕ → Digit

/-- The floor-based digits of the real fractional part, including leading zeros. -/
def ternaryDigits (z : ℝ) : TernaryWord :=
  Real.digits (Int.fract z) 3

/-- A contiguous palindrome of length `L` starting at position `s`, zero-based. -/
def PalindromeAt (w : TernaryWord) (s L : ℕ) : Prop :=
  ∀ j : ℕ, j < L → w (s + j) = w (s + (L - 1 - j))

def PalindromeBound (w : TernaryWord) (k : ℕ) : Prop :=
  ∀ s L : ℕ, PalindromeAt w s L → L ≤ k

def UniversalCap (k : ℕ) : Prop :=
  ∀ τ : ℝ, ∃ x : ℝ, x ∈ cantorSet ∧ PalindromeBound (ternaryDigits (x + τ)) k

/-- One addition column; the carry on the right is `c'`. -/
def Column (u a y : Digit) (c c' : Fin 2) : Prop :=
  a ≠ 1 ∧ a.val + u.val + c'.val = y.val + 3 * c.val

instance (u a y : Digit) (c c' : Fin 2) :
    Decidable (Column u a y c c') := by
  unfold Column
  infer_instance

theorem palindrome_trim {w : TernaryWord} {s L : ℕ}
    (h : PalindromeAt w s L) (hL : 2 ≤ L) :
    PalindromeAt w (s + 1) (L - 2) := by
  intro j hj
  have hleft : s + 1 + j = s + (j + 1) := by omega
  have hright : s + 1 + (L - 2 - 1 - j) = s + (L - 1 - (j + 1)) := by omega
  rw [hleft, hright]
  exact h (j + 1) (by omega)

theorem palindrome_reduces {w : TernaryWord} {s L m : ℕ}
    (h : PalindromeAt w s L) (hm : m ≤ L) :
    ∃ t l : ℕ, s ≤ t ∧ t + l ≤ s + L ∧ (l = m ∨ l = m + 1) ∧
      PalindromeAt w t l := by
  induction L using Nat.strong_induction_on generalizing s with
  | ind L ih =>
    by_cases hsmall : L ≤ m + 1
    · exact ⟨s, L, le_rfl, le_rfl, by omega, h⟩
    · obtain ⟨t, l, hst, ht, hl, hp⟩ := ih (L - 2) (by omega) (s := s + 1)
        (palindrome_trim h (by omega)) (by omega)
      exact ⟨t, l, by omega, by omega, hl, hp⟩

theorem palindromeBound_of_local {w : TernaryWord} {k : ℕ}
    (h : ∀ s, ¬ PalindromeAt w s (k + 1) ∧ ¬ PalindromeAt w s (k + 2)) :
    PalindromeBound w k := by
  intro s L hp
  by_contra hn
  obtain ⟨t, l, _, _, hl, ht⟩ := palindrome_reduces hp (m := k + 1) (by omega)
  rcases hl with rfl | rfl
  · exact (h t).1 ht
  · exact (h t).2 ht

end CantorPalindrome
