import MathProblems.ParkingFunctions.BinaryReduction
import MathProblems.ParkingFunctions.TieElimination
import MathProblems.ParkingFunctions.ClassificationCore
import MathProblems.ParkingFunctions.EvenDirection
import MathProblems.ParkingFunctions.OddDirection
import MathProblems.ParkingFunctions.Maximum
import MathProblems.ParkingFunctions.SpecificationBridge
import MathProblems.ParkingFunctions.SmallCases

/-! The complete maximizing-word classification for positive parking lengths. -/

namespace ParkingFunctions

theorem nonalternating_strictly_dominated {n : ℕ} (hn : 3 ≤ n)
    (w : List Sign) (hw : w.length = n-1) (ha : ¬ IsAlternating n w) :
    ∃ v : List Sign, IsAlternating n v ∧ classSize n w < classSize n v := by
  apply nonalternating_dominated defect _ _ w hw ha
  · intro u hu hbin hnalt
    obtain ⟨v, hv, hvb, hd, hle, hstrict⟩ := binary_repair hn u hu hbin hnalt
    exact ⟨v, by simpa [hu] using hv, hvb, hd, hle, hstrict⟩
  · intro u hu ht
    obtain ⟨v, hv, hc, hle, hstrict⟩ := tie_repair hn u hu ht
    exact ⟨v, by simpa [hu] using hv, hc, hle, hstrict⟩

/-- At length at least three a class with a tie cannot maximize. -/
theorem tied_strictly_dominated {n : ℕ} (hn : 3 ≤ n)
    (w : List Sign) (hw : w.length = n-1) (ht : Sign.T ∈ w) :
    ∃ v : List Sign, IsAlternating n v ∧ classSize n w < classSize n v := by
  apply nonalternating_strictly_dominated hn w hw
  intro halt
  rcases halt with h | h
  · exact tie_not_mem_alt (d := .A) (by decide) _ (h ▸ ht)
  · exact tie_not_mem_alt (d := .D) (by decide) _ (h ▸ ht)

/-- The only maximizing encodings, with both short exceptional lengths. -/
theorem maximizing_encoding_iff {n : ℕ} (hn : 1 ≤ n)
    (w : List Sign) (hw : w.length = n-1) :
    IsMaximizer n w ↔
      (n = 1 ∧ w = []) ∨ n = 2 ∨
      (3 ≤ n ∧ Odd n ∧ w = alt .A (n-1)) ∨
      (4 ≤ n ∧ Even n ∧ (w = alt .A (n-1) ∨ w = alt .D (n-1))) := by
  apply classification_of_domination hn _ (classSize_alt_odd_strict n)
    (fun _ => classSize_alt_even n) w hw
  exact fun h3 u hu hun => nonalternating_strictly_dominated h3 u hu hun

theorem alternatingA_maximizes {n : ℕ} (hn : 1 ≤ n) :
    IsMaximizer n (alt .A (n-1)) := by
  apply (maximizing_encoding_iff hn _ (length_alt .A _)).2
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · rcases Nat.even_or_odd n with he | ho
    · have h4 : 4 ≤ n := by have := Nat.even_iff.mp he; omega
      exact Or.inr (Or.inr (Or.inr ⟨h4, he, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h3, ho, rfl⟩))

theorem odd_unique_maximum {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (w : List Sign)
    (hw : w.length = n-1) : IsMaximizer n w ↔ w = alt .A (n-1) := by
  rw [maximizing_encoding_iff (by omega) w hw]
  constructor
  · rintro (⟨h, _⟩ | h | ⟨_, _, h⟩ | ⟨_, he, _⟩)
    · omega
    · omega
    · exact h
    · simp only [Nat.odd_iff, Nat.even_iff] at ho he; omega
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨hn, ho, h⟩))

theorem even_maximizers {n : ℕ} (hn : 4 ≤ n) (he : Even n) (w : List Sign)
    (hw : w.length = n-1) :
    IsMaximizer n w ↔ w = alt .A (n-1) ∨ w = alt .D (n-1) := by
  rw [maximizing_encoding_iff (by omega) w hw]
  constructor
  · rintro (⟨h, _⟩ | h | ⟨_, ho, _⟩ | ⟨_, _, h⟩)
    · omega
    · omega
    · simp only [Nat.odd_iff, Nat.even_iff] at ho he; omega
    · exact h
  · intro h
    exact Or.inr (Or.inr (Or.inr ⟨hn, he, h⟩))

theorem maximum_value {n : ℕ} (hn : 1 ≤ n) :
    maximumClassSize n = classSize n (alt .A (n-1)) :=
  maximumClassSize_eq_of_maximizer (length_alt .A _) (alternatingA_maximizes hn)

end ParkingFunctions
