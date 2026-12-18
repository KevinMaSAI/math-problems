import MathProblems.ParkingFunctions.Basic

namespace ParkingFunctions

theorem IsParking.perm {a b : List ℕ} (h : IsParking a) (hp : a.Perm b) : IsParking b := by
  refine ⟨fun x hx => h.1 x (hp.mem_iff.mpr hx), ?_⟩
  intro t ht
  rw [← (hp.filter (· ≤ t)).length_eq]
  exact h.2 t (hp.length_eq.symm ▸ ht)

theorem IsParking.le_length {a : List ℕ} (h : IsParking a) {x : ℕ} (hx : x ∈ a) :
    x ≤ a.length := by
  have he : (a.filter (· ≤ a.length)).length = a.length :=
    Nat.le_antisymm (List.length_filter_le ..) (h.2 _ (Nat.le_refl _))
  exact of_decide_eq_true ((List.length_filter_eq_length_iff.mp he) x hx)

theorem IsParking.lower {p s : List ℕ} {x y : ℕ}
    (h : IsParking (p ++ x :: s)) (hy : 0 < y) (hyx : y ≤ x) :
    IsParking (p ++ y :: s) := by
  constructor
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hp | rfl | hs
    · exact h.1 z (List.mem_append_left _ hp)
    · exact hy
    · exact h.1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
  · intro t ht
    have h' := h.2 t (by simpa using ht)
    simp only [List.filter_append, List.filter_cons, List.length_append] at h' ⊢
    by_cases hxt : x ≤ t
    · have hyt : y ≤ t := by omega
      simpa [hxt, hyt] using h'
    · simp [hxt] at h'
      by_cases hyt : y ≤ t
      · simp [hyt]; omega
      · simpa [hyt] using h'

/-- The threshold count increases exactly by the multiplicity of the new value. -/
theorem threshold_succ (a : List ℕ) (x : ℕ) :
    (a.filter (· ≤ x + 1)).length = (a.filter (· ≤ x)).length + a.count (x + 1) := by
  induction a with
  | nil => simp
  | cons y a ih =>
    by_cases hyx : y ≤ x
    · have he : y ≠ x + 1 := by omega
      have hle : y ≤ x + 1 := by omega
      simpa [hyx, hle, he, Nat.add_right_comm, Nat.add_comm, Nat.add_left_comm] using ih
    · by_cases he : y = x + 1
      · subst y
        simp [hyx, ih, Nat.add_assoc]
      · have hle : ¬ y ≤ x + 1 := by omega
        simpa [hyx, hle, he] using ih

theorem IsParking.raise {p s : List ℕ} {x : ℕ}
    (h : IsParking (p ++ x :: s)) (hdup : x ∈ p ++ s) :
    IsParking (p ++ (x + 1) :: s) := by
  have hx : 0 < x := h.1 x (by simp)
  have hxn : x ≤ (p ++ x :: s).length := h.le_length (by simp)
  have hdup' := List.count_pos_iff.mpr hdup
  rw [List.count_append] at hdup'
  have htwo : 2 ≤ (p ++ x :: s).count x := by simp; omega
  have hbase := h.2 (x - 1) (by omega)
  have heq := threshold_succ (p ++ x :: s) (x - 1)
  rw [show x - 1 + 1 = x by omega] at heq
  constructor
  · intro z hz
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with hp | rfl | hs
    · exact h.1 z (List.mem_append_left _ hp)
    · omega
    · exact h.1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hs))
  · intro t ht
    have ht' := h.2 t (by simpa using ht)
    by_cases htx : t = x
    · subst t
      have hgap : x + 1 ≤ ((p ++ x :: s).filter (· ≤ x)).length := by omega
      simp [show ¬ x + 1 ≤ x by omega] at hgap ⊢
      omega
    · simp only [List.filter_append, List.filter_cons, List.length_append] at ht' ⊢
      by_cases hxt : x ≤ t
      · have hxt' : x + 1 ≤ t := by omega
        simpa [hxt, hxt'] using ht'
      · have hxt' : ¬ x + 1 ≤ t := by omega
        simpa [hxt, hxt'] using ht'

theorem IsParking.not_two_max {a : List ℕ} (h : IsParking a) :
    a.count a.length ≤ 1 := by
  by_cases hl : a.length = 0
  · have he : a = [] := List.length_eq_zero_iff.mp hl
    simp [he]
  · have he := threshold_succ a (a.length - 1)
    rw [show a.length - 1 + 1 = a.length by omega] at he
    have hbase := h.2 (a.length - 1) (by omega)
    have htop := List.length_filter_le (fun x => decide (x ≤ a.length)) a
    omega

/-- A word with small entries and at most one exceptional maximum is parking. -/
theorem parking_of_ones_twos_max {a : List ℕ} (hn : 3 ≤ a.length)
    (hone : 1 ∈ a) (hvals : ∀ x ∈ a, x = 1 ∨ x = 2 ∨ x = a.length)
    (hmax : a.count a.length ≤ 1) : IsParking a := by
  constructor
  · intro x hx
    rcases hvals x hx with rfl | rfl | rfl <;> omega
  · intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    by_cases ht1 : t = 1
    · subst t
      exact List.length_filter_pos_iff.mpr ⟨1, hone, by decide⟩
    have hall : (a.filter (· ≤ a.length)).length = a.length := by
      apply List.length_filter_eq_length_iff.mpr
      intro x hx
      rcases hvals x hx with rfl | rfl | rfl <;> simp <;> omega
    by_cases htn : t = a.length
    · simpa [htn] using Nat.le_of_eq hall.symm
    have he : (a.filter (· ≤ t)) = a.filter (· ≤ a.length - 1) := by
      apply List.filter_congr
      intro x hx
      rcases hvals x hx with rfl | rfl | rfl <;> simp <;> omega
    have hstep := threshold_succ a (a.length - 1)
    rw [show a.length - 1 + 1 = a.length by omega, hall] at hstep
    rw [he]
    omega

theorem parking_range (n : ℕ) : IsParking ((List.range n).map Nat.succ) := by
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    omega
  · intro t ht
    simp only [List.length_map, List.length_range] at ht
    have hn : n = t + (n - t) := by omega
    have he : ((List.range n).map Nat.succ).filter (· ≤ t) = (List.range t).map Nat.succ := by
      rw [hn, List.range_add, List.map_append, List.filter_append]
      have hleft : (((List.range t).map Nat.succ).filter (· ≤ t)) =
          (List.range t).map Nat.succ := by
        apply List.filter_eq_self.mpr
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have := List.mem_range.mp hi
        exact decide_eq_true (by omega)
      have hright : (((List.range (n - t)).map (t + ·)).map Nat.succ).filter (· ≤ t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        simp; omega
      rw [hleft, hright, List.append_nil]
    rw [he, List.length_map, List.length_range]
    exact Nat.le_refl _

theorem parking_of_perm_range {a : List ℕ}
    (h : a.Perm ((List.range a.length).map Nat.succ)) : IsParking a :=
  (parking_range _).perm h.symm

/-- On a nondecreasing list, the threshold condition is exactly the
usual coordinate bound in the definition of a parking function. -/
theorem parking_sorted_iff {a : List ℕ} (hs : a.Pairwise (· ≤ ·)) :
    IsParking a ↔ (∀ x ∈ a, 0 < x) ∧ ∀ i (hi : i < a.length), a[i] ≤ i + 1 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i hi
    by_contra hn
    have hdrop : ((a.drop i).filter (· ≤ i + 1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      have hij : i+j < a.length := by
        rw [List.length_drop] at hj
        omega
      have he : a[i] ≤ a[i+j] := by
        by_cases hj0 : j = 0
        · subst j; simp
        · exact List.pairwise_iff_getElem.mp hs i (i+j) hi hij (by omega)
      simp; omega
    have hlen : (a.filter (· ≤ i+1)).length ≤ i := by
      calc
        (a.filter (· ≤ i+1)).length =
            (((a.take i) ++ (a.drop i)).filter (· ≤ i+1)).length := by
          rw [List.take_append_drop]
        _ = ((a.take i).filter (· ≤ i+1)).length := by rw [List.filter_append, hdrop, List.append_nil]
        _ ≤ i := by
          have hle := List.length_filter_le (fun x => decide (x ≤ i+1)) (a.take i)
          rw [List.length_take_of_le (by omega)] at hle
          exact hle
    have hcount := h.2 (i+1) (by omega)
    omega
  · rintro ⟨hp, hb⟩
    refine ⟨hp, ?_⟩
    intro t ht
    have htake : (a.take t).filter (· ≤ t) = a.take t := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      have hlt : i < t := by simpa [List.length_take_of_le ht] using hi
      exact decide_eq_true (by have := hb i (by omega); omega)
    calc
      t = (a.take t).length := (List.length_take_of_le ht).symm
      _ ≤ ((a.take t).filter (· ≤ t)).length + ((a.drop t).filter (· ≤ t)).length := by
        rw [htake]; omega
      _ = (a.filter (· ≤ t)).length := by
        rw [← List.length_append, ← List.filter_append, List.take_append_drop]

/-- The order-statistic definition using an explicit nondecreasing rearrangement. -/
theorem parking_iff_sorted_rearrangement (a : List ℕ) :
    IsParking a ↔ ∃ b : List ℕ, a.Perm b ∧ b.Pairwise (· ≤ ·) ∧
      (∀ x ∈ b, 0 < x) ∧ ∀ i (hi : i < b.length), b[i] ≤ i + 1 := by
  constructor
  · intro h
    let le : ℕ → ℕ → Bool := fun x y => decide (x ≤ y)
    let b := a.mergeSort le
    have hperm : b.Perm a := List.mergeSort_perm a le
    have hsort : b.Pairwise (· ≤ ·) := by
      have hsort := List.pairwise_mergeSort (le := le)
        (fun x y z hxy hyz => by simp [le] at *; omega)
        (fun x y => by simp [le]; omega) a
      simpa [le, b] using hsort
    exact ⟨b, hperm.symm, hsort, (parking_sorted_iff hsort).mp (h.perm hperm.symm)⟩
  · rintro ⟨b, hperm, hsort, hpos, hbound⟩
    exact ((parking_sorted_iff hsort).mpr ⟨hpos, hbound⟩).perm hperm.symm

end ParkingFunctions
