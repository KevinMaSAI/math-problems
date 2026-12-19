import MathProblems.CantorPalindrome.Basic

namespace CantorUniformTranslation

open CantorPalindrome

/-- Carries at the cuts just outside the as yet unprocessed block. -/
abbrev CarryPair := Fin 2 × Fin 2

/-- Include every pair: the search is independent of the actual outside cuts. -/
def allCarries : List CarryPair := [(0,0), (0,1), (1,0), (1,1)]

private def allDigits : List Digit := [0,1,2]

private theorem finTwo_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  have h : c.val < 2 := c.isLt
  have hc : c.val = 0 ∨ c.val = 1 := by omega
  rcases hc with he | he
  · exact Or.inl (Fin.ext he)
  · exact Or.inr (Fin.ext he)

theorem mem_allCarries (b : CarryPair) : b ∈ allCarries := by
  rcases b with ⟨l,r⟩
  rcases finTwo_cases l with rfl | rfl <;>
    rcases finTwo_cases r with rfl | rfl <;> decide

private theorem mem_allDigits (d : Digit) : d ∈ allDigits := by
  have h : d.val < 3 := d.isLt
  have hd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
  rcases hd with h0 | h1 | h2
  · have he : d = 0 := Fin.ext h0
    subst d; decide
  · have he : d = 1 := Fin.ext h1
    subst d; decide
  · have he : d = 2 := Fin.ext h2
    subst d; decide

/-- A legal Cantor digit can be 0 or 2. Use addition only, with no truncated subtraction. -/
def columnPossible (u d : Digit) (l r : Fin 2) : Bool :=
  decide (u.val + r.val = d.val + 3*l.val) ||
    decide (2 + u.val + r.val = d.val + 3*l.val)

theorem columnPossible_of_column {u a d : Digit} {l r : Fin 2}
    (h : Column u a d l r) : columnPossible u d l r = true := by
  have ha : a.val < 3 := a.isLt
  have ha1 : a.val ≠ 1 := fun he => h.1 (Fin.ext he)
  have he : a.val = 0 ∨ a.val = 2 := by omega
  rcases he with he | he
  · have h' := h.2
    simp only [he, Nat.zero_add] at h'
    simp [columnPossible, h']
  · have h' := h.2
    simp only [he] at h'
    simp [columnPossible, h']

theorem columnPossible_iff {u d : Digit} {l r : Fin 2} :
    columnPossible u d l r = true ↔ ∃ a : Digit, Column u a d l r := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h0 | h2
    · exact ⟨0, by decide, by simpa using of_decide_eq_true h0⟩
    · exact ⟨2, by decide, by simpa using of_decide_eq_true h2⟩
  · rintro ⟨a, ha⟩
    exact columnPossible_of_column ha

/-- Right-hand columns have the reversed carry orientation when moving inward. -/
def transition (u v : Digit) (before after : CarryPair) : Bool :=
  allDigits.any fun d =>
    columnPossible u d before.1 after.1 &&
      columnPossible v d after.2 before.2

theorem transition_of_columns {u v a b d : Digit} {l r l' r' : Fin 2}
    (hL : Column u a d l l') (hR : Column v b d r' r) :
    transition u v (l,r) (l',r') = true := by
  unfold transition
  apply List.any_eq_true.mpr
  exact ⟨d, mem_allDigits d, by simp [columnPossible_of_column hL, columnPossible_of_column hR]⟩

theorem transition_iff {u v : Digit} {p q : CarryPair} :
    transition u v p q = true ↔
      ∃ a b d : Digit, Column u a d p.1 q.1 ∧ Column v b d q.2 p.2 := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hd
    obtain ⟨a, ha⟩ := columnPossible_iff.mp hl
    obtain ⟨b, hb⟩ := columnPossible_iff.mp hr
    exact ⟨a, b, d, ha, hb⟩
  · rintro ⟨a, b, d, ha, hb⟩
    exact transition_of_columns ha hb

/-- Filter the four states rather than accumulating duplicate paths. -/
def step (u v : Digit) (before : List CarryPair) : List CarryPair :=
  allCarries.filter fun after => before.any fun p => transition u v p after

theorem mem_step_of_columns {u v a b d : Digit} {l r l' r' : Fin 2}
    {before : List CarryPair} (hp : (l,r) ∈ before)
    (hL : Column u a d l l') (hR : Column v b d r' r) :
    (l',r') ∈ step u v before := by
  apply List.mem_filter.mpr
  exact ⟨mem_allCarries _, List.any_eq_true.mpr ⟨(l,r), hp, transition_of_columns hL hR⟩⟩

theorem mem_step_iff {u v : Digit} {q : CarryPair} {before : List CarryPair} :
    q ∈ step u v before ↔
      ∃ p ∈ before, ∃ a b d : Digit, Column u a d p.1 q.1 ∧ Column v b d q.2 p.2 := by
  constructor
  · intro h
    obtain ⟨p, hp, htr⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    exact ⟨p, hp, transition_iff.mp htr⟩
  · rintro ⟨p, hp, a, b, d, ha, hb⟩
    exact mem_step_of_columns hp ha hb

/-- Possible carry pairs after processing `j` matched digits inward from both ends. -/
def inward (u : TernaryWord) (s L : ℕ) : ℕ → List CarryPair
  | 0 => allCarries
  | j + 1 => step (u (s+j)) (u (s+(L-1-j))) (inward u s L j)

theorem actual_mem_inward {u a y : TernaryWord} {c : ℕ → Fin 2} {s L : ℕ}
    (hcol : ∀ i, Column (u i) (a i) (y i) (c i) (c (i+1)))
    (hpal : PalindromeAt y s L) (j : ℕ) (hj : 2*j ≤ L) :
    (c (s+j), c (s+(L-j))) ∈ inward u s L j := by
  induction j with
  | zero => exact mem_allCarries _
  | succ j ih =>
    have hj' : 2*j ≤ L := by omega
    have hleft := hcol (s+j)
    have hright := hcol (s+(L-1-j))
    have hq : s+(L-1-j)+1 = s+(L-j) := by omega
    have hy := hpal j (by omega)
    rw [hq, ← hy] at hright
    have he : s+(L-(j+1)) = s+(L-1-j) := by omega
    rw [inward, he]
    exact mem_step_of_columns (ih hj') hleft hright

/-- The two carries refer to the same cut at the middle of an even block. -/
def evenAccept (u : TernaryWord) (s h : ℕ) : Bool :=
  (inward u s (2*h) h).any fun p => decide (p.1 = p.2)

/-- An odd block leaves one central addition column to be checked. -/
def oddAccept (u : TernaryWord) (s h : ℕ) : Bool :=
  (inward u s (2*h+1) h).any fun p =>
    allDigits.any fun d => columnPossible (u (s+h)) d p.1 p.2

theorem evenAccept_iff {u : TernaryWord} {s h : ℕ} :
    evenAccept u s h = true ↔ ∃ p ∈ inward u s (2*h) h, p.1 = p.2 := by
  simp only [evenAccept, List.any_eq_true, decide_eq_true_eq]

theorem oddAccept_iff {u : TernaryWord} {s h : ℕ} :
    oddAccept u s h = true ↔
      ∃ p ∈ inward u s (2*h+1) h, ∃ a d : Digit, Column (u (s+h)) a d p.1 p.2 := by
  constructor
  · intro hh
    obtain ⟨p, hp, hd⟩ := List.any_eq_true.mp hh
    obtain ⟨d, _, hcol⟩ := List.any_eq_true.mp hd
    obtain ⟨a, ha⟩ := columnPossible_iff.mp hcol
    exact ⟨p, hp, a, d, ha⟩
  · rintro ⟨p, hp, a, d, hcol⟩
    exact List.any_eq_true.mpr
      ⟨p, hp, List.any_eq_true.mpr ⟨d, mem_allDigits d, columnPossible_of_column hcol⟩⟩

theorem evenAccept_of_palindrome {u a y : TernaryWord} {c : ℕ → Fin 2} {s h : ℕ}
    (hcol : ∀ i, Column (u i) (a i) (y i) (c i) (c (i+1)))
    (hpal : PalindromeAt y s (2*h)) : evenAccept u s h = true := by
  have hm := actual_mem_inward hcol hpal h (by omega)
  rw [show 2*h-h=h by omega] at hm
  exact List.any_eq_true.mpr ⟨(c (s+h), c (s+h)), hm, by simp⟩

theorem oddAccept_of_palindrome {u a y : TernaryWord} {c : ℕ → Fin 2} {s h : ℕ}
    (hcol : ∀ i, Column (u i) (a i) (y i) (c i) (c (i+1)))
    (hpal : PalindromeAt y s (2*h+1)) : oddAccept u s h = true := by
  have hm := actual_mem_inward hcol hpal h (by omega)
  rw [show s+(2*h+1-h)=s+h+1 by omega] at hm
  refine List.any_eq_true.mpr ⟨(c (s+h), c (s+h+1)), hm, ?_⟩
  exact List.any_eq_true.mpr ⟨y (s+h), mem_allDigits _, columnPossible_of_column (hcol _)⟩

theorem inward_congr (u v : TernaryWord) (s t L j : ℕ)
    (h : ∀ k, u (s+k) = v (t+k)) : inward u s L j = inward v t L j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [inward, h, ih]

theorem evenAccept_congr (u v : TernaryWord) (s t h : ℕ)
    (he : ∀ k, u (s+k) = v (t+k)) : evenAccept u s h = evenAccept v t h := by
  rw [evenAccept, evenAccept, inward_congr u v s t _ _ he]

theorem oddAccept_congr (u v : TernaryWord) (s t h : ℕ)
    (he : ∀ k, u (s+k) = v (t+k)) : oddAccept u s h = oddAccept v t h := by
  rw [oddAccept, oddAccept, inward_congr u v s t _ _ he, he]

end CantorUniformTranslation
