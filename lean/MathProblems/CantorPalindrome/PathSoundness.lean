import MathProblems.CantorPalindrome.Automaton

namespace CantorPalindrome

/-- The automaton remembers precisely the most recent digits, newest first. -/
theorem path_suffix (k : ℕ) (u a y : TernaryWord) (p : ℕ → State)
    (hp : p 0 ∈ initial)
    (h : ∀ i, step k (u i) (p i) (p (i+1)) (a i) (y i)) :
    ∀ i, (p i).2.length = min (k+1) i ∧
      ∀ j (hj : j < (p i).2.length), (p i).2[j]'hj = y (i-1-j) := by
  intro i
  induction i with
  | zero => simp [initial_length hp]
  | succ i ih =>
    have hnext := (h i).2.2
    constructor
    · rw [hnext, List.length_take, List.length_cons, ih.1]
      omega
    · intro j hj
      have hj' : j < ((y i :: (p i).2).take (k+1)).length := by
        simpa only [hnext] using hj
      have hsmall : j < min (k+1) ((p i).2.length + 1) := by
        simpa only [List.length_take, List.length_cons] using hj'
      have heq : (p (i+1)).2[j] =
          ((y i :: (p i).2).take (k+1))[j]'hj' := by
        have hh := congrArg (fun l : List Digit => l[j]?) hnext
        simpa only [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.some.injEq]
          using hh
      rw [heq, List.getElem_take]
      cases j with
      | zero => simp
      | succ j =>
        have hj'' : j < (p i).2.length := by omega
        rw [List.getElem_cons_succ, ih.2 j hj'']
        congr 1
        omega

/-- A checked path excludes every occurrence of the two forbidden lengths. -/
theorem path_palindromeBound (k : ℕ) (u a y : TernaryWord) (p : ℕ → State)
    (hp : p 0 ∈ initial)
    (h : ∀ i, step k (u i) (p i) (p (i+1)) (a i) (y i)) :
    PalindromeBound y k := by
  apply palindromeBound_of_local
  intro s
  have forbid (L : ℕ) (hL : L = k+1 ∨ L = k+2) :
      ¬ PalindromeAt y s L := by
    intro pal
    let n := s + L - 1
    let w := y n :: (p n).2
    have hn := path_suffix k u a y p hp h n
    have hwlen : L ≤ w.length := by
      change L ≤ (p n).2.length + 1
      rw [hn.1]
      dsimp [n]
      omega
    have hword (j : ℕ) (hj : j < w.length) : w[j] = y (n-j) := by
      cases j with
      | zero => simp [w]
      | succ j =>
        have hj' : j < (p n).2.length := by simpa [w] using hj
        rw [show w[j+1] = (p n).2[j]'hj' from rfl, hn.2 j hj']
        congr 1
        omega
    have hrefl : (w.take L).reverse = w.take L := by
      apply List.ext_getElem (by simp)
      intro j hj hj'
      have hlen : (w.take L).length = L := List.length_take_of_le hwlen
      have hjL : j < L := by omega
      have hij : L-1-j < L := by omega
      rw [List.getElem_reverse, List.getElem_take, List.getElem_take, hword, hword]
      have he : (w.take L).length - 1 - j = L - 1 - j := by rw [hlen]
      rw [he]
      have h1 : n - (L - 1 - j) = s + j := by dsimp [n]; omega
      have h2 : n - j = s + (L - 1 - j) := by dsimp [n]; omega
      rw [h1, h2]
      exact pal j hjL
    exact safeSuffix_of_eq_true (h n).2.1 hL hwlen hrefl
  exact ⟨forbid (k+1) (Or.inl rfl), forbid (k+2) (Or.inr rfl)⟩

end CantorPalindrome
