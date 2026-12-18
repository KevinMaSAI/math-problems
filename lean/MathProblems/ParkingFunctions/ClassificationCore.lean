import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.WordOps

namespace ParkingFunctions

def IsAlternating (n : ℕ) (w : List Sign) : Prop :=
  w = alt .A (n-1) ∨ w = alt .D (n-1)

private theorem alt_mem_binary (d : Sign) (m : ℕ) (hd : d ≠ .T) :
    .T ∉ alt d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    have hf : d.flip ≠ .T := by cases d <;> simp_all
    simpa [alt, Ne.symm hd] using ih d.flip hf

/-- Weak intermediate repairs suffice when the first alternating target is strict. -/
theorem binary_dominated {n : ℕ} (rank : List Sign → ℕ)
    (repair : ∀ w : List Sign, w.length = n-1 → .T ∉ w → ¬ IsAlternating n w →
      ∃ v : List Sign, v.length = n-1 ∧ .T ∉ v ∧ rank v < rank w ∧
        classSize n w ≤ classSize n v ∧
        (IsAlternating n v → classSize n w < classSize n v))
    (w : List Sign) (hw : w.length = n-1) (hb : .T ∉ w) (ha : ¬ IsAlternating n w) :
    ∃ z : List Sign, IsAlternating n z ∧ classSize n w < classSize n z := by
  induction hr : rank w using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    obtain ⟨v, hv, hvb, hlt, hle, hlast⟩ := repair w hw hb ha
    by_cases hvAlt : IsAlternating n v
    · exact ⟨v, hvAlt, hlast hvAlt⟩
    · obtain ⟨z, hz, hstrict⟩ := ih (rank v) (hr ▸ hlt) v hv hvb hvAlt rfl
      exact ⟨z, hz, lt_of_le_of_lt hle hstrict⟩

theorem nonalternating_dominated {n : ℕ} (rank : List Sign → ℕ)
    (binary : ∀ w : List Sign, w.length = n-1 → .T ∉ w → ¬ IsAlternating n w →
      ∃ v : List Sign, v.length = n-1 ∧ .T ∉ v ∧ rank v < rank w ∧
        classSize n w ≤ classSize n v ∧
        (IsAlternating n v → classSize n w < classSize n v))
    (tie : ∀ w : List Sign, w.length = n-1 → .T ∈ w →
      ∃ v : List Sign, v.length = n-1 ∧ v.count .T < w.count .T ∧
        classSize n w ≤ classSize n v ∧
        (IsAlternating n v → classSize n w < classSize n v))
    (w : List Sign) (hw : w.length = n-1) (ha : ¬ IsAlternating n w) :
    ∃ z : List Sign, IsAlternating n z ∧ classSize n w < classSize n z := by
  induction hr : w.count .T using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    by_cases hT : .T ∈ w
    · obtain ⟨v, hv, hlt, hle, hlast⟩ := tie w hw hT
      by_cases hvAlt : IsAlternating n v
      · exact ⟨v, hvAlt, hlast hvAlt⟩
      · obtain ⟨z, hz, hstrict⟩ := ih (v.count .T) (hr ▸ hlt) v hv hvAlt rfl
        exact ⟨z, hz, lt_of_le_of_lt hle hstrict⟩
    · exact binary_dominated rank binary w hw hT ha

theorem class_two (w : List Sign) (hw : w.length = 1) :
    classSize 2 w = 1 := by
  cases w with
  | nil => simp at hw
  | cons d ds =>
    have hd : ds = [] := List.length_eq_zero_iff.mp (by have hl : ds.length + 1 = 1 := hw; omega)
    subst ds
    cases d
    · exact class_two_ascent
    · exact class_two_descent
    · exact class_two_tie

theorem classification_of_domination {n : ℕ} (hn : 1 ≤ n)
    (dom : 3 ≤ n → ∀ w : List Sign, w.length = n-1 → ¬ IsAlternating n w →
      ∃ z : List Sign, IsAlternating n z ∧ classSize n w < classSize n z)
    (odd_strict : 3 ≤ n → Odd n →
      classSize n (alt .D (n-1)) < classSize n (alt .A (n-1)))
    (even_eq : 4 ≤ n → Even n →
      classSize n (alt .A (n-1)) = classSize n (alt .D (n-1)))
    (w : List Sign) (hw : w.length = n-1) :
    IsMaximizer n w ↔
      (n = 1 ∧ w = []) ∨ n = 2 ∨
      (3 ≤ n ∧ Odd n ∧ w = alt .A (n-1)) ∨
      (4 ≤ n ∧ Even n ∧ (w = alt .A (n-1) ∨ w = alt .D (n-1))) := by
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · have hw' : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    subst w
    constructor
    · intro _
      exact Or.inl ⟨rfl, rfl⟩
    · intro _ v hv
      have : v = [] := List.length_eq_zero_iff.mp (by simpa using hv)
      subst v
      exact le_rfl
  · constructor
    · intro _
      exact Or.inr (Or.inl rfl)
    · intro _ v hv
      rw [class_two v hv, class_two w hw]
  · rcases Nat.even_or_odd n with he | ho
    · have h4 : 4 ≤ n := by
        have := Nat.even_iff.mp he
        omega
      have eq := even_eq h4 he
      constructor
      · intro h
        refine Or.inr (Or.inr (Or.inr ⟨h4, he, ?_⟩))
        by_contra hnot
        obtain ⟨z, hz, hlt⟩ := dom h3 w hw hnot
        exact (Nat.not_le_of_lt hlt) (h z (by rcases hz with rfl | rfl <;> simp))
      · intro hm
        have aw : IsAlternating n w := by
          rcases hm with ⟨h, _⟩ | h | ⟨_, h, _⟩ | ⟨_, _, h⟩
          · omega
          · omega
          · simp only [Nat.even_iff, Nat.odd_iff] at he h; omega
          · exact h
        have hsize : classSize n w = classSize n (alt .A (n-1)) := by
          rcases aw with h | h
          · rw [h]
          · rw [h, eq]
        intro v hv
        rw [hsize]
        by_cases hvAlt : IsAlternating n v
        · rcases hvAlt with h | h
          · rw [h]
          · rw [h, ← eq]
        · obtain ⟨z, hz, hlt⟩ := dom h3 v hv hvAlt
          rcases hz with h | h
          · rw [h] at hlt
            exact hlt.le
          · rw [h, ← eq] at hlt
            exact hlt.le
    · have lt := odd_strict h3 ho
      constructor
      · intro h
        have hwAlt : IsAlternating n w := by
          by_contra hnot
          obtain ⟨z, hz, hlt⟩ := dom h3 w hw hnot
          exact (Nat.not_le_of_lt hlt) (h z (by rcases hz with rfl | rfl <;> simp))
        have hwA : w = alt .A (n-1) := by
          rcases hwAlt with h' | h'
          · exact h'
          · rw [h'] at h
            exact ((Nat.not_le_of_lt lt) (h _ (length_alt .A _))).elim
        exact Or.inr (Or.inr (Or.inl ⟨h3, ho, hwA⟩))
      · intro hm
        have hwA : w = alt .A (n-1) := by
          rcases hm with ⟨h, _⟩ | h | ⟨_, _, h⟩ | ⟨_, h, _⟩
          · omega
          · omega
          · exact h
          · simp only [Nat.even_iff, Nat.odd_iff] at ho h; omega
        intro v hv
        rw [hwA]
        by_cases hvAlt : IsAlternating n v
        · rcases hvAlt with h | h
          · rw [h]
          · rw [h]
            exact lt.le
        · obtain ⟨z, hz, hlt⟩ := dom h3 v hv hvAlt
          rcases hz with h | h
          · rw [h] at hlt
            exact hlt.le
          · rw [h] at hlt
            exact (hlt.trans lt).le

end ParkingFunctions
