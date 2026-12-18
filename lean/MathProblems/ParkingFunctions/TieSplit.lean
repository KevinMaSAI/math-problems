import MathProblems.ParkingFunctions.WordOps
import MathProblems.ParkingFunctions.Cardinality

namespace ParkingFunctions

theorem rightmost_tie {w : List Sign} (ht : .T ∈ w) :
    ∃ p r : List Sign, w = p ++ .T :: r ∧ .T ∉ r := by
  induction w with
  | nil => simp at ht
  | cons d w ih =>
    by_cases hn : .T ∈ w
    · obtain ⟨p, r, he, hnr⟩ := ih hn
      exact ⟨d :: p, r, congrArg (List.cons d) he, hnr⟩
    · have hd : d = .T := by simpa [List.mem_cons, hn, eq_comm] using ht
      exact ⟨[], w, by simp [hd], hn⟩

/-- Split a sequence at a known in-bounds zero-based position. -/
theorem exists_split_position {α : Type*} (a : List α) (j : ℕ) (hj : j < a.length) :
    ∃ (p : List α) (x : α) (s : List α), a = p ++ x :: s ∧ p.length = j := by
  induction j generalizing a with
  | zero =>
    cases a with
    | nil => simp at hj
    | cons x s => exact ⟨[], x, s, rfl, rfl⟩
  | succ j ih =>
    cases a with
    | nil => simp at hj
    | cons a l =>
      obtain ⟨p, x, s, he, hp⟩ := ih l (by simp at hj ⊢; omega)
      exact ⟨a::p, x, s, congrArg (List.cons a) he, by simp [hp]⟩

/-- Splitting at a shared endpoint partitions the comparison encoding. -/
theorem encode_overlap (p : List ℕ) (x : ℕ) (s : List ℕ) :
    encode (p ++ x :: s) = encode (p ++ [x]) ++ encode (x :: s) := by
  induction p with
  | nil => simp
  | cons y p ih =>
    cases p with
    | nil => simp
    | cons z p =>
      simpa only [List.cons_append, encode_cons_cons] using
        congrArg (List.cons (compareSign y z)) ih

theorem encode_split_overlap {a : List ℕ} {p r : List Sign}
    (h : encode a = p ++ r) (hne : a ≠ []) :
    ∃ l x s, a = l ++ x :: s ∧ l.length = p.length ∧
      encode (l ++ [x]) = p ∧ encode (x :: s) = r := by
  have hlen := congrArg List.length h
  simp only [List.length_append, length_encode] at hlen
  have ha : 0 < a.length := List.length_pos_iff.mpr hne
  obtain ⟨l, x, s, hea, hel⟩ := exists_split_position a p.length (by omega)
  rw [hea, encode_overlap] at h
  have hprefix : (encode (l ++ [x])).length = p.length := by simp [hel]
  have hf := List.append_inj h hprefix
  exact ⟨l, x, s, hea, hel, hf.1, hf.2⟩

theorem encode_split_tie {a : List ℕ} {p r : List Sign}
    (h : encode a = p ++ .T :: r) :
    ∃ l x s, a = l ++ x :: x :: s ∧ l.length = p.length ∧
      encode (l ++ [x]) = p ∧ encode (x :: s) = r := by
  have hne : a ≠ [] := by
    intro ha; subst a
    have hl := congrArg List.length h
    simp at hl
  obtain ⟨l, x, s, hl, hl', hp, hs⟩ := encode_split_overlap h hne
  cases s with
  | nil => simp at hs
  | cons y s =>
    simp only [encode_cons_cons, List.cons.injEq, compareSign_eq_T] at hs
    obtain ⟨rfl, hr⟩ := hs
    exact ⟨l, x, s, hl, hl', hp, hr⟩

/-- Recover a cut at the end of a nonempty block of comparisons. -/
theorem encode_split_after {x : ℕ} {s : List ℕ} {q u : List Sign}
    (h : encode (x :: s) = q ++ u) (hq : q ≠ []) :
    ∃ m z r, s = m ++ z :: r ∧ m.length + 1 = q.length ∧
      encode (x :: (m ++ [z])) = q ∧ encode (z :: r) = u := by
  obtain ⟨l, z, r, hx, hl, hq', hu⟩ := encode_split_overlap h (by simp)
  cases l with
  | nil => exact (hq (List.length_eq_zero_iff.mp hl.symm)).elim
  | cons y m =>
    simp only [List.cons_append, List.cons.injEq] at hx
    obtain ⟨rfl, hs⟩ := hx
    exact ⟨m, z, r, hs, hl, by simpa only [List.cons_append] using hq', hu⟩

theorem encode_append_right (b r : List ℕ) (hb : b ≠ []) :
    encode (b ++ r) = encode b ++ encode (b.getLastD 0 :: r) := by
  let z := b.getLast hb
  have he : b.dropLast ++ [z] = b := List.dropLast_append_getLast hb
  have hz : b.getLastD 0 = z := by
    rw [← he, List.getLastD_concat]
  have haux : encode ((b.dropLast ++ [z]) ++ r) =
      encode (b.dropLast ++ [z]) ++ encode (z :: r) := by
    rw [List.append_assoc]
    exact encode_overlap b.dropLast z r
  rw [he, hz] at *
  exact haux

theorem encode_append_left (p b : List ℕ) (hb : b ≠ []) :
    encode (p ++ b) = encode (p ++ [b.headD 0]) ++ encode b := by
  cases b with
  | nil => exact (hb rfl).elim
  | cons x s => exact encode_overlap p x s

/-- Use a single relation to certify a fixed-target injection and its strict images. -/
theorem tie_class_compare {n : ℕ} {w v : List Sign}
    (R : List ℕ → List ℕ → Prop)
    (hR : ∀ a ∈ parkingClass n w, ∃ b ∈ parkingClass n v, R a b)
    (hinj : ∀ a a' b, a ∈ parkingClass n w → a' ∈ parkingClass n w → R a b → R a' b → a = a')
    (hmiss : (v = alt .A (n-1) ∨ v = alt .D (n-1)) →
      ∃ b ∈ parkingClass n v, ∀ a ∈ parkingClass n w, ¬ R a b) :
    classSize n w ≤ classSize n v ∧
      ((v = alt .A (n-1) ∨ v = alt .D (n-1)) → classSize n w < classSize n v) := by
  classical
  let f (a : List ℕ) := if h : a ∈ parkingClass n w then (hR a h).choose else []
  have hf : ∀ a ∈ parkingClass n w, f a ∈ parkingClass n v ∧ R a (f a) := by
    intro a ha
    simpa only [f, dif_pos ha] using (hR a ha).choose_spec
  have hfi : Set.InjOn f (parkingClass n w) := by
    intro a ha a' ha' he
    exact hinj a a' (f a') ha ha' (he ▸ (hf a ha).2) (hf a' ha').2
  refine ⟨classSize_le_of_injection f (fun a ha => (hf a ha).1) hfi, ?_⟩
  intro hv
  obtain ⟨b, hb, hn⟩ := hmiss hv
  exact classSize_lt_of_injection f (fun a ha => (hf a ha).1) hfi b hb
    (fun a ha he => hn a ha (he ▸ (hf a ha).2))

end ParkingFunctions
