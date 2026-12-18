import MathProblems.ParkingFunctions.WordOps

namespace ParkingFunctions

private theorem even_two_ends_of_length (s : List ℕ) (hs : 2 ≤ s.length) :
    ∃ a m b, s = a :: (m ++ [b]) := by
  cases s with
  | nil => simp at hs
  | cons a u =>
    have hu : u ≠ [] := by
      intro he
      simp [he] at hs
    exact ⟨a, u.dropLast, u.getLast hu,
      congrArg (a :: ·) (List.dropLast_append_getLast hu).symm⟩

/-- Reverse the entries other than the two endpoints. -/
def interiorReverse : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: u => a :: ((b :: u).dropLast.reverse ++ [(b :: u).getLastD 0])

@[simp] private theorem interiorReverse_ends (a b : ℕ) (m : List ℕ) :
    interiorReverse (a :: (m ++ [b])) = a :: (m.reverse ++ [b]) := by
  cases m with
  | nil => rfl
  | cons x m =>
    simp only [← List.cons_append]
    change a :: (((x :: m) ++ [b]).dropLast.reverse ++
      [((x :: m) ++ [b]).getLastD 0]) = _
    rw [List.dropLast_append_of_ne_nil (by simp), List.getLastD_concat]
    simp

private theorem interiorReverse_perm (s : List ℕ) : (interiorReverse s).Perm s := by
  by_cases hs : 2 ≤ s.length
  · obtain ⟨a, m, b, rfl⟩ := even_two_ends_of_length s hs
    rw [interiorReverse_ends]
    exact ((List.reverse_perm m).append_right [b]).cons a
  · cases s with
    | nil => exact List.Perm.refl _
    | cons a m =>
      cases m with
      | nil => exact List.Perm.refl _
      | cons b m => simp at hs

private theorem interiorReverse_involution (s : List ℕ) :
    interiorReverse (interiorReverse s) = s := by
  by_cases hs : 2 ≤ s.length
  · obtain ⟨a, m, b, rfl⟩ := even_two_ends_of_length s hs
    simp only [interiorReverse_ends, List.reverse_reverse]
  · cases s with
    | nil => rfl
    | cons a m =>
      cases m with
      | nil => rfl
      | cons b m => simp at hs

private theorem interiorReverse_head (s : List ℕ) :
    (interiorReverse s).headD 0 = s.headD 0 := by
  cases s with
  | nil => rfl
  | cons a m =>
    cases m with
    | nil => rfl
    | cons b m => rfl

private theorem interiorReverse_last (s : List ℕ) :
    (interiorReverse s).getLastD 0 = s.getLastD 0 := by
  by_cases hs : 2 ≤ s.length
  · obtain ⟨a, m, b, rfl⟩ := even_two_ends_of_length s hs
    rw [interiorReverse_ends]
    simp only [← List.cons_append, List.getLastD_concat]
  · cases s with
    | nil => rfl
    | cons a m =>
      cases m with
      | nil => rfl
      | cons b m => simp at hs

private theorem reverse_headD {α : Type*} (s : List α) (a : α) :
    s.reverse.headD a = s.getLastD a := by
  simp only [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]

private theorem reverse_getLastD {α : Type*} (s : List α) (a : α) :
    s.reverse.getLastD a = s.headD a := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?_getD]

/-- A full reversal is used precisely when its new last entry preserves the boundary. -/
def evenRepair (d : Sign) (t : ℕ) (s : List ℕ) : List ℕ :=
  if compareSign (s.headD 0) t = d then s.reverse else interiorReverse s

/-- The image head distinguishes the full and interior reversals. -/
def evenUnrepair (d : Sign) (t : ℕ) (s : List ℕ) : List ℕ :=
  if compareSign (s.headD 0) t = d then s.reverse else interiorReverse s

theorem evenRepair_perm (d : Sign) (t : ℕ) (s : List ℕ) :
    (evenRepair d t s).Perm s := by
  unfold evenRepair
  split
  · exact List.reverse_perm _
  · exact interiorReverse_perm _

theorem evenUnrepair_evenRepair {d : Sign} {t : ℕ} {s : List ℕ}
    (hbound : compareSign (s.getLastD 0) t = d) :
    evenUnrepair d t (evenRepair d t s) = s := by
  by_cases h : compareSign (s.headD 0) t = d
  · simp only [evenRepair, evenUnrepair, ite_eq_left h, reverse_headD, ite_eq_left hbound,
      List.reverse_reverse]
  · simp only [evenRepair, evenUnrepair, ite_eq_right h, interiorReverse_head,
      interiorReverse_involution]

theorem evenRepair_inj {d : Sign} {t : ℕ} {s r : List ℕ}
    (hs : compareSign (s.getLastD 0) t = d) (hr : compareSign (r.getLastD 0) t = d)
    (h : evenRepair d t s = evenRepair d t r) :
    s = r :=
  (evenUnrepair_evenRepair hs).symm.trans
    ((congrArg (evenUnrepair d t) h).trans (evenUnrepair_evenRepair hr))

theorem evenRepair_boundary {d : Sign} {t : ℕ} {s : List ℕ}
    (hbound : compareSign (s.getLastD 0) t = d) :
    compareSign ((evenRepair d t s).getLastD 0) t = d := by
  unfold evenRepair
  split
  next h => rwa [reverse_getLastD]
  next h => rwa [interiorReverse_last]


private theorem with_ends_encoding (a b : ℕ) (m : List ℕ) (hm : m ≠ []) :
    encode (a :: (m ++ [b])) =
      compareSign a (m.headD 0) :: (encode m ++ [compareSign (m.getLastD 0) b]) := by
  rw [← List.cons_append, encode_append (a :: m) [b] (by simp) (by simp)]
  cases m with
  | nil => exact (hm rfl).elim
  | cons x m =>
    simp only [encode_cons_cons, List.headD_cons, encode_singleton, List.append_nil,
      List.cons_append, List.getLastD_eq_getLast?, List.getLast?_cons_cons]

private theorem first_alt_sign (d : Sign) (m : ℕ) (hm : 0 < m) :
    (alt d m).headD .T = d := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem last_alt_sign (d : Sign) (m : ℕ) (hm : Odd m) :
    (alt d m).getLastD .T = d := by
  rw [← reverse_headD, alt_reverse_odd d hm]
  apply first_alt_sign
  simp only [Nat.odd_iff] at hm
  omega

private theorem encoded_end_comparisons {d : Sign} {a b : ℕ} {m : List ℕ}
    (hm : m ≠ []) (ho : Odd ((a :: (m ++ [b])).length - 1))
    (halt : encode (a :: (m ++ [b])) = alt d ((a :: (m ++ [b])).length - 1)) :
    compareSign a (m.headD 0) = d ∧ compareSign (m.getLastD 0) b = d := by
  rw [with_ends_encoding _ _ _ hm] at halt
  have hf := congrArg (fun w : List Sign => w.headD .T) halt
  have hl := congrArg (fun w : List Sign => w.getLastD .T) halt
  constructor
  · rw [first_alt_sign d _ (by simp)] at hf
    exact hf
  · rw [last_alt_sign d _ ho, ← List.cons_append, List.getLastD_concat] at hl
    exact hl

private theorem boundary_transitive {d : Sign} {a y t : ℕ}
    (hd : d ≠ .T) (h₁ : compareSign a y = d) (h₂ : compareSign y t = d) :
    compareSign a t = d := by
  cases d <;> simp_all <;> omega

private theorem interior_boundary_comparisons {d : Sign} {a b t f l : ℕ}
    (hd : d ≠ .T) (h : compareSign a t ≠ d) (hb : compareSign b t = d)
    (hf : compareSign a f = d) (hl : compareSign l b = d) :
    compareSign a l = d.flip ∧ compareSign f b = d.flip := by
  cases d <;> simp_all <;> omega

/-- Repair the first two equal strict comparisons after an even alternating prefix. -/
theorem evenRepair_spec {d : Sign} {s : List ℕ} {t : ℕ}
    (hd : d ≠ .T) (hlen : 2 ≤ s.length) (heven : Even s.length)
    (halt : encode s = alt d (s.length-1)) (hbound : compareSign (s.getLastD 0) t = d) :
    encode (evenRepair d t s) = alt d.flip (s.length-1) ∧
      compareSign ((evenRepair d t s).getLastD 0) t = d := by
  refine ⟨?_, evenRepair_boundary hbound⟩
  have ho : Odd (s.length-1) := by
    simp only [Nat.even_iff, Nat.odd_iff] at heven ⊢
    omega
  have hrev : encode s.reverse = alt d.flip (s.length-1) := by
    rw [encode_reverse, halt, alt_reverse_odd d ho, alt_flip]
  rw [← hrev]
  unfold evenRepair
  split
  · rfl
  next h =>
    obtain ⟨a, m, b, rfl⟩ := even_two_ends_of_length s hlen
    have ha : compareSign a t ≠ d := h
    have hb : compareSign b t = d := by
      simpa only [← List.cons_append, List.getLastD_concat] using hbound
    by_cases hm : m = []
    · subst m
      have hab : compareSign a b = d := by
        simpa using halt
      exact (ha (boundary_transitive hd hab hb)).elim
    · obtain ⟨hf, hl⟩ := encoded_end_comparisons hm ho halt
      obtain ⟨hnewfirst, hnewlast⟩ := interior_boundary_comparisons hd ha hb hf hl
      have hr : (a :: (m ++ [b])).reverse = b :: (m.reverse ++ [a]) := by
        simp only [List.reverse_cons, List.reverse_append]
        rfl
      have hmr : m.reverse ≠ [] := by simpa using hm
      rw [interiorReverse_ends, hr,
        with_ends_encoding a b _ hmr, with_ends_encoding b a _ hmr,
        reverse_headD, reverse_getLastD, hnewfirst, hnewlast,
        compareSign_swap (m.getLastD 0) b, compareSign_swap a (m.headD 0), hf, hl]

private theorem first_source_sign {s : List ℕ} {d : Sign}
    (hlen : 2 ≤ s.length) (halt : encode s = alt d (s.length-1))
    (P : ℕ → Prop) (hp : ∀ x ∈ s, P x) :
    ∃ b, compareSign (s.headD 0) b = d ∧ P b := by
  cases s with
  | nil => simp at hlen
  | cons a m =>
    cases m with
    | nil => simp at hlen
    | cons b m =>
      refine ⟨b, ?_, hp b (by simp)⟩
      have hf := congrArg (fun w : List Sign => w.headD .T) halt
      rw [first_alt_sign d _ (by simp)] at hf
      exact hf

/-- An ascent repair cannot move a maximum allowed value to its first position. -/
theorem evenRepair_A_head_lt {s : List ℕ} {t n : ℕ}
    (hlen : 2 ≤ s.length) (halt : encode s = alt .A (s.length-1))
    (hbound : compareSign (s.getLastD 0) t = .A) (ht : t ≤ n)
    (hvalues : ∀ x ∈ s, x ≤ n) :
    (evenRepair .A t s).headD 0 < n := by
  unfold evenRepair
  split
  · rw [reverse_headD]
    exact Nat.lt_of_lt_of_le (compareSign_eq_A.mp hbound) ht
  · rw [interiorReverse_head]
    obtain ⟨b, hb, hbn⟩ := first_source_sign hlen halt (· ≤ n) hvalues
    exact Nat.lt_of_lt_of_le (compareSign_eq_A.mp hb) hbn

/-- A descent repair cannot move the value one to its first position. -/
theorem evenRepair_D_one_lt_head {s : List ℕ} {t : ℕ}
    (hlen : 2 ≤ s.length) (halt : encode s = alt .D (s.length-1))
    (hbound : compareSign (s.getLastD 0) t = .D) (ht : 1 ≤ t)
    (hvalues : ∀ x ∈ s, 0 < x) :
    1 < (evenRepair .D t s).headD 0 := by
  unfold evenRepair
  split
  · rw [reverse_headD]
    exact Nat.lt_of_le_of_lt ht (compareSign_eq_D.mp hbound)
  · rw [interiorReverse_head]
    obtain ⟨b, hb, hbp⟩ := first_source_sign hlen halt (0 < ·) hvalues
    exact Nat.lt_of_le_of_lt (show 1 ≤ b by omega) (compareSign_eq_D.mp hb)


/-- Apply the repair to the first `k` values, leaving the right-hand suffix untouched. -/
def evenRepairAt (d : Sign) (k : ℕ) (a : List ℕ) : List ℕ :=
  evenRepair d ((a.drop k).headD 0) (a.take k) ++ a.drop k

theorem evenRepairAt_perm (d : Sign) (k : ℕ) (a : List ℕ) :
    (evenRepairAt d k a).Perm a := by
  unfold evenRepairAt
  simpa only [List.take_append_drop] using
    (evenRepair_perm d ((a.drop k).headD 0) (a.take k)).append_right (a.drop k)

theorem evenRepairAt_of_append {d : Sign} {k : ℕ} {l r : List ℕ}
    (hlen : l.length = k) :
    evenRepairAt d k (l ++ r) = evenRepair d (r.headD 0) l ++ r := by
  subst k
  simp only [evenRepairAt, List.take_left, List.drop_left]

theorem evenRepairAt_inj_of_append {d : Sign} {k : ℕ} {l₁ r₁ l₂ r₂ : List ℕ}
    (hl₁ : l₁.length = k) (hl₂ : l₂.length = k)
    (hb₁ : compareSign (l₁.getLastD 0) (r₁.headD 0) = d)
    (hb₂ : compareSign (l₂.getLastD 0) (r₂.headD 0) = d)
    (h : evenRepairAt d k (l₁ ++ r₁) = evenRepairAt d k (l₂ ++ r₂)) :
    l₁ ++ r₁ = l₂ ++ r₂ := by
  rw [evenRepairAt_of_append hl₁, evenRepairAt_of_append hl₂] at h
  have h₂₁ := (evenRepair_perm d (r₁.headD 0) l₁).length_eq.trans hl₁
  have h₂₂ := (evenRepair_perm d (r₂.headD 0) l₂).length_eq.trans hl₂
  have hr : r₁ = r₂ := by
    have h' := congrArg (List.drop k) h
    rw [← h₂₁, List.drop_left, h₂₁, ← h₂₂, List.drop_left] at h'
    exact h'
  subst r₂
  have hl : evenRepair d (r₁.headD 0) l₁ = evenRepair d (r₁.headD 0) l₂ := by
    have h' := congrArg (List.take k) h
    rw [← h₂₁, List.take_left, h₂₁, ← h₂₂, List.take_left] at h'
    exact h'
  rw [evenRepair_inj hb₁ hb₂ hl]

end ParkingFunctions
