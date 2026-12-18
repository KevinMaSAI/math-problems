import MathProblems.CantorPalindrome.Basic

namespace CantorPalindrome

/-- The carry at the current cut, and the most recent output digits in reverse order. -/
abbrev State := Fin 2 × List Digit

def safeSuffix (k : ℕ) (l : List Digit) : Bool :=
  !(decide (k + 1 ≤ l.length) && decide ((l.take (k + 1)).reverse = l.take (k + 1))) &&
  !(decide (k + 2 ≤ l.length) && decide ((l.take (k + 2)).reverse = l.take (k + 2)))

theorem safeSuffix_of_eq_true {k : ℕ} {l : List Digit} (h : safeSuffix k l = true)
    {n : ℕ} (hn : n = k + 1 ∨ n = k + 2) (hle : n ≤ l.length) :
    (l.take n).reverse ≠ l.take n := by
  intro hp
  rcases hn with rfl | rfl <;> simp [safeSuffix, hle, hp] at h

/-- A transition labelled by its chosen Cantor digit and output digit. -/
def step (k : ℕ) (u : Digit) (p q : State) (a y : Digit) : Prop :=
  Column u a y p.1 q.1 ∧ safeSuffix k (y :: p.2) = true ∧
    q.2 = (y :: p.2).take (k + 1)

theorem step_target_length {k : ℕ} {u : Digit} {p q : State} {a y : Digit}
    (h : step k u p q a y) : q.2.length ≤ k + 1 := by
  rw [h.2.2, List.length_take]
  exact Nat.min_le_left _ _

def initial : List State := [(0, []), (1, [])]

theorem initial_length {p : State} (h : p ∈ initial) : p.2.length = 0 := by
  simp [initial] at h
  rcases h with rfl | rfl <;> rfl

private def choices : List (Fin 2 × Digit × Digit) :=
  [0, 1].flatMap fun c =>
    ([0, 2] : List Digit).flatMap fun a =>
      ([0, 1, 2] : List Digit).map fun y => (c, a, y)

theorem carry_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  have hc := c.isLt
  rcases (show c.val = 0 ∨ c.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem digit_cases (y : Digit) : y = 0 ∨ y = 1 ∨ y = 2 := by
  have hy := y.isLt
  rcases (show y.val = 0 ∨ y.val = 1 ∨ y.val = 2 by omega) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem mem_choices (a y : Digit) (ha : a ≠ 1) (c : Fin 2) :
    (c, a, y) ∈ choices := by
  have hc : c ∈ ([0,1] : List (Fin 2)) := by
    rcases carry_cases c with rfl | rfl <;> decide
  have ha' : a ∈ ([0,2] : List Digit) := by
    rcases digit_cases a with rfl | rfl | rfl
    · decide
    · exact (ha rfl).elim
    · decide
  have hy : y ∈ ([0,1,2] : List Digit) := by
    rcases digit_cases y with rfl | rfl | rfl <;> decide
  unfold choices
  exact List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr
    ⟨a, ha', List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩

/-- Computation uses only additive carry arithmetic, avoiding truncated subtraction. -/
def next (k : ℕ) (u : Digit) (p : State) : List State :=
  choices.filterMap fun (c, a, y) =>
    if a ≠ 1 ∧ a.val + u.val + c.val = y.val + 3 * p.1.val ∧
        safeSuffix k (y :: p.2) = true then
      some (c, (y :: p.2).take (k + 1))
    else none

theorem next_iff {k : ℕ} {u : Digit} {p q : State} :
    q ∈ next k u p ↔ ∃ a y, step k u p q a y := by
  rw [next, List.mem_filterMap]
  constructor
  · rintro ⟨⟨c, a, y⟩, _, h⟩
    change (if a ≠ 1 ∧ a.val + u.val + c.val = y.val + 3 * p.1.val ∧
      safeSuffix k (y :: p.2) = true then some (c, (y :: p.2).take (k + 1))
      else none) = some q at h
    split at h
    next hh =>
      have heq : (c, (y :: p.2).take (k + 1)) = q := Option.some.inj h
      subst q
      exact ⟨a, y, ⟨hh.1, hh.2.1⟩, hh.2.2, rfl⟩
    next => cases h
  · rintro ⟨a, y, hcol, hsafe, hword⟩
    refine ⟨(q.1, a, y), mem_choices a y hcol.1 q.1, ?_⟩
    change (if a ≠ 1 ∧ a.val + u.val + q.1.val = y.val + 3 * p.1.val ∧
      safeSuffix k (y :: p.2) = true then some (q.1, (y :: p.2).take (k + 1))
      else none) = some q
    rw [ite_eq_left ⟨hcol.1, hcol.2, hsafe⟩]
    exact congrArg some (Prod.ext rfl hword.symm)

def run (k : ℕ) (states : List State) (us : List Digit) : List State :=
  us.foldl (fun ps u => ps.flatMap (next k u)) states

def reachable (k : ℕ) (us : List Digit) : List State := run k initial us

@[simp] theorem reachable_nil (k : ℕ) : reachable k [] = initial := rfl

theorem reachable_append_singleton (k : ℕ) (us : List Digit) (u : Digit) :
    reachable k (us ++ [u]) = (reachable k us).flatMap (next k u) := by
  simp [reachable, run, List.foldl_append]

end CantorPalindrome
