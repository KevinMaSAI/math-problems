import MathProblems.DoubledGraphs.CycleChord
import MathProblems.DoubledGraphs.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Group.Nat.Even

open scoped BigOperators
open Finset

namespace DoubledGraphs

private theorem symmetricSum_even {V : Type*} [DecidableEq V]
    (w : V → V → ℕ) (hs : ∀ x y, w x y = w y x)
    (hd : ∀ x, w x x = 0) (s : Finset V) :
    Even (∑ x ∈ s, ∑ y ∈ s, w x y) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hd, zero_add]
    have hi : (∑ x ∈ s, ∑ y ∈ insert a s, w x y) =
        (∑ x ∈ s, w x a) + (∑ x ∈ s, ∑ y ∈ s, w x y) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_insert ha]
    rw [hi]
    have hb : (∑ y ∈ s, w a y) = ∑ x ∈ s, w x a := by
      apply Finset.sum_congr rfl
      intro x _
      exact hs a x
    rw [hb]
    obtain ⟨m, hm⟩ := ih
    exact ⟨(∑ x ∈ s, w x a) + m, by omega⟩

private theorem oddSet_even {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℕ) (hs : ∀ x y, w x y = w y x) (hd : ∀ x, w x x = 0)
    (b : Finset V) (hb : ∀ x, x ∈ b ↔ Odd (∑ y, w x y)) : Even b.card := by
  have htotal := symmetricSum_even w hs hd (Finset.univ : Finset V)
  have hv (x : V) : (∑ y, w x y) % 2 = if x ∈ b then 1 else 0 := by
    split_ifs with hx
    · obtain ⟨m, hm⟩ := (hb x).1 hx
      omega
    · by_contra hn
      apply hx
      apply (hb x).2
      exact ⟨(∑ y, w x y) / 2, by omega⟩
  have hmod (s : Finset V) : (∑ x ∈ s, ∑ y, w x y) % 2 =
      (∑ x ∈ s, (∑ y, w x y) % 2) % 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      omega
  have heq : (∑ x : V, (∑ y, w x y) % 2) = b.card := by
    simp only [hv]
    rw [← Finset.sum_filter]
    simp
  have hm := hmod (Finset.univ : Finset V)
  rw [heq] at hm
  obtain ⟨m, hm'⟩ := htotal
  exact ⟨b.card / 2, by omega⟩


section Defects

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of neighbors of a vertex within a specified vertex subset. -/
def inducedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V) : ℕ :=
  (s.filter (G.Adj x)).card

omit [Fintype V] in
private theorem inducedDegree_compl_add (F : SimpleGraph V) [DecidableRel F.Adj]
    (s : Finset V) (x : V) (hx : x ∈ s) :
    inducedDegree F s x + inducedDegree Fᶜ s x = s.card - 1 := by
  unfold inducedDegree
  have hdis : Disjoint (s.filter (F.Adj x)) (s.filter (Fᶜ.Adj x)) := by
    rw [Finset.disjoint_left]
    intro y hf hg
    exact ((SimpleGraph.compl_adj F x y).mp (Finset.mem_filter.mp hg).2).2 (Finset.mem_filter.mp hf).2
  rw [← Finset.card_union_of_disjoint hdis, ← Finset.card_erase_of_mem hx]
  congr 1
  ext y
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
  constructor
  · rintro (⟨hy, ha⟩ | ⟨hy, hne, _⟩)
    · exact ⟨ha.ne.symm, hy⟩
    · exact ⟨hne.symm, hy⟩
  · rintro ⟨hne, hy⟩
    by_cases ha : F.Adj x y
    · exact Or.inl ⟨hy, ha⟩
    · exact Or.inr ⟨hy, hne.symm, ha⟩

omit [DecidableEq V] in
private theorem inducedDegree_le (F : SimpleGraph V) [DecidableRel F.Adj]
    (s : Finset V) (x : V) : inducedDegree F s x ≤ F.degree x := by
  classical
  unfold inducedDegree
  rw [← F.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro y hy
  simpa using (Finset.mem_filter.mp hy).2

end Defects

private theorem arc_mem_neighbors {k : ℕ} (hk : 3 ≤ k) (s : Finset (Fin (2*k+1)))
    (x : Fin (2*k+1)) (hx : 3 ≤ x.val) (hd : 2 ≤ inducedDegree (cycleChord k) s x) :
    (⟨x.val - 1, by have := x.isLt; omega⟩ : Fin (2*k+1)) ∈ s ∧
    (⟨if x.val = 2*k then 0 else x.val + 1, by have := x.isLt; split <;> omega⟩ : Fin (2*k+1)) ∈ s := by
  have hxlt := x.isLt
  let p : Fin (2*k+1) := ⟨x.val - 1, by omega⟩
  let q : Fin (2*k+1) := ⟨if x.val = 2*k then 0 else x.val + 1, by split <;> omega⟩
  change p ∈ s ∧ q ∈ s
  have hn (y : Fin (2*k+1)) (ha : (cycleChord k).Adj x y) : y = p ∨ y = q := by
    have hylt := y.isLt
    change cycleChordAdj k x y at ha
    rcases ha.2 with h | h | h | h | h | h
    · right
      apply Fin.ext
      simp only [q]
      split <;> omega
    · left
      apply Fin.ext
      simp only [p]
      omega
    · right
      apply Fin.ext
      simp [q, h.1, h.2]
    · omega
    · omega
    · omega
  have hb (u v : Fin (2*k+1)) (h : ∀ y, (cycleChord k).Adj x y → y = u ∨ y = v)
      (hu : u ∉ s) : inducedDegree (cycleChord k) s x ≤ 1 := by
    unfold inducedDegree
    calc
      _ ≤ ({v} : Finset _).card := Finset.card_le_card (by
        intro y hy
        obtain ⟨hys, hya⟩ := Finset.mem_filter.mp hy
        rcases h y hya with he | he
        · exact (hu (he ▸ hys)).elim
        · simpa using he)
      _ = 1 := Finset.card_singleton _
  constructor
  · by_contra hnp
    have hh := hb p q hn hnp
    omega
  · by_contra hnq
    have hh := hb q p (fun y h => (hn y h).symm) hnq
    omega

private theorem arc_large {k : ℕ} (hk : 3 ≤ k) (s : Finset (Fin (2*k+1)))
    (hm : ∀ x ∈ s, 2 ≤ inducedDegree (cycleChord k) s x)
    (x : Fin (2*k+1)) (hx : x ∈ s) (hval : 3 ≤ x.val) : 2*k ≤ s.card := by
  have hxlt := x.isLt
  let P (i : ℕ) := ∀ hi : i < 2*k+1, (⟨i, hi⟩ : Fin (2*k+1)) ∈ s
  have step (i : ℕ) (hi : i < 2*k+1) (h3 : 3 ≤ i) (h : P i) :
      P (i-1) ∧ P (if i = 2*k then 0 else i+1) := by
    let v : Fin (2*k+1) := ⟨i, hi⟩
    have hh := arc_mem_neighbors hk s v h3 (hm v (h hi))
    exact ⟨fun _ => hh.1, fun _ => hh.2⟩
  have down (i : ℕ) : ∀ j, 2 ≤ j → j ≤ i → i ≤ 2*k → P i → P j := by
    induction i with
    | zero => intro j hj hji; omega
    | succ i ih =>
      intro j hj hji hi hp
      by_cases he : j = i + 1
      · simpa [he] using hp
      · have hpre := (step (i+1) (by omega) (by omega) hp).1
        simpa using ih j hj (by omega) (by omega) (by simpa using hpre)
  have up (j : ℕ) : x.val ≤ j → j ≤ 2*k → P j := by
    induction j with
    | zero => omega
    | succ j ih =>
      intro hxj hj
      by_cases he : x.val = j+1
      · rw [← he]
        intro hi
        exact hx
      · have hnext := (step j (by omega) (by omega) (ih (by omega) (by omega))).2
        simpa [show j ≠ 2*k by omega] using hnext
  have hall (j : ℕ) (h2 : 2 ≤ j) (hn : j ≤ 2*k) : P j := by
    by_cases hxj : x.val ≤ j
    · exact up j hxj hn
    · exact down x.val j h2 (by omega) (by omega) (fun _ => hx)
  have h0 : P 0 := by
    simpa using (step (2*k) (by omega) (by omega) (hall (2*k) (by omega) (by omega))).2
  have hs : (Finset.univ.erase (⟨1, by omega⟩ : Fin (2*k+1))) ⊆ s := by
    intro y hy
    have hylt := y.isLt
    have hy1 := (Finset.mem_erase.mp hy).1
    by_cases h : y.val = 0
    · have he : y = 0 := Fin.ext (by simpa using h)
      subst y
      exact h0 (by omega)
    · have h' : y.val ≠ 1 := fun he => hy1 (Fin.ext he)
      exact hall y.val (by omega) (by omega) y.isLt
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem exists_label_ge_three {k : ℕ} (hk : 3 ≤ k)
    (s : Finset (Fin (2*k+1))) (hs : 3 < s.card) :
    ∃ x ∈ s, 3 ≤ x.val := by
  by_contra! h
  let trio : Finset (Fin (2*k+1)) := {0, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hsub : s ⊆ trio := by
    intro x hx
    have hv := h x hx
    have hh : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
    simp only [trio, Finset.mem_insert, Finset.mem_singleton]
    rcases hh with hh | hh | hh
    · exact Or.inl (Fin.ext hh)
    · exact Or.inr (Or.inl (Fin.ext hh))
    · exact Or.inr (Or.inr (Fin.ext hh))
  have hc := Finset.card_le_card hsub
  have htrio : trio.card = 3 := by simp [trio, Fin.ext_iff]
  omega

private theorem exists_nonchord_endpoint {k : ℕ} (hk : 3 ≤ k)
    (s : Finset (Fin (2*k+1))) (hs : 2 < s.card) :
    ∃ x ∈ s, x.val ≠ 0 ∧ x.val ≠ 2 := by
  by_contra! h
  let pair : Finset (Fin (2*k+1)) := {0, ⟨2, by omega⟩}
  have hsub : s ⊆ pair := by
    intro x hx
    have hh : x.val = 0 ∨ x.val = 2 := by
      by_cases h0 : x.val = 0
      · exact Or.inl h0
      · exact Or.inr (h x hx h0)
    simp only [pair, Finset.mem_insert, Finset.mem_singleton]
    exact hh.elim (fun h0 => Or.inl (Fin.ext h0)) (fun h2 => Or.inr (Fin.ext h2))
  have hc := Finset.card_le_card hsub
  have hpair : pair.card = 2 := by simp [pair, Fin.ext_iff]
  omega

/-- An admissible defective partition of the family graph has a second part of size k. -/
theorem family_defective_partition_card {k : ℕ} (hk : 3 ≤ k)
    (b : Finset (Fin (2*k+1)))
    (ha : ∀ x ∈ bᶜ, inducedDegree (familyGraph k) bᶜ x ≤ k-1)
    (hb : ∀ x ∈ b, inducedDegree (familyGraph k) b x ≤ k-2) :
    b.card = k := by
  let a := bᶜ
  have hsum : a.card + b.card = 2*k+1 := by
    have h := Finset.card_compl_add_card b
    simp [a]
  have hcl (s : Finset (Fin (2*k+1))) (x : Fin (2*k+1)) (hx : x ∈ s) :
      inducedDegree (cycleChord k) s x + inducedDegree (familyGraph k) s x =
        s.card - 1 := inducedDegree_compl_add (cycleChord k) s x hx
  have hcarda : a.card ≤ k+2 := by
    by_contra! h
    obtain ⟨x, hx, h0, h2⟩ := exists_nonchord_endpoint hk a (by omega)
    have hh := hcl a x hx
    have hle := inducedDegree_le (cycleChord k) a x
    rw [cycleChord_degree (by omega : 2 ≤ k) x, ite_eq_right (not_or.mpr ⟨h0, h2⟩)] at hle
    have hga := ha x hx
    change inducedDegree (familyGraph k) a x ≤ k - 1 at hga
    omega
  have hcardb : b.card ≤ k+1 := by
    by_contra! h
    obtain ⟨x, hx, h0, h2⟩ := exists_nonchord_endpoint hk b (by omega)
    have hh := hcl b x hx
    have hle := inducedDegree_le (cycleChord k) b x
    rw [cycleChord_degree (by omega : 2 ≤ k) x, ite_eq_right (not_or.mpr ⟨h0, h2⟩)] at hle
    have hgb := hb x hx
    omega
  by_contra hneq
  by_cases hh : b.card < k
  · obtain ⟨x, hx, hx3⟩ := exists_label_ge_three hk a (by omega)
    have hbig := arc_large hk a (fun y hy => by
      have he := hcl a y hy
      have hga := ha y hy
      change inducedDegree (familyGraph k) a y ≤ k - 1 at hga
      omega) x hx hx3
    omega
  · obtain ⟨x, hx, hx3⟩ := exists_label_ge_three hk b (by omega)
    have hbig := arc_large hk b (fun y hy => by
      have he := hcl b y hy
      have hgb := hb y hy
      omega) x hx hx3
    omega

/-- The parity-decorated defective partition is impossible when k is odd. -/
theorem family_parity_partition_obstruction {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (C : Coloring (familyGraph k)) (b : Finset (Fin (2*k+1)))
    (ha : ∀ x ∈ bᶜ, inducedDegree (familyGraph k) bᶜ x ≤ k-1)
    (hb : ∀ x ∈ b, inducedDegree (familyGraph k) b x ≤ k-2)
    (hea : ∀ x ∈ bᶜ, Even (C.red x))
    (hob : ∀ x ∈ b, Odd (C.red x)) : False := by
  classical
  have hc := family_defective_partition_card hk b ha hb
  have he := oddSet_even C.weight C.symm C.weight_diag b (fun x => by
    change x ∈ b ↔ Odd (C.red x)
    refine ⟨hob x, ?_⟩
    intro ho
    by_contra hx
    have heven := hea x (by simpa using hx)
    obtain ⟨p, hp⟩ := heven
    obtain ⟨q, hq⟩ := ho
    omega)
  rw [hc] at he
  obtain ⟨p, hp⟩ := he
  obtain ⟨q, hq⟩ := hodd
  omega


/-- The ordinary defective partition itself exists: split the consecutive labels at k. -/
theorem family_defective_partition_exists {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : Finset (Fin (2*k+1)),
      (∀ x ∈ bᶜ, inducedDegree (familyGraph k) bᶜ x ≤ k-1) ∧
      (∀ x ∈ b, inducedDegree (familyGraph k) b x ≤ k-2) := by
  let b : Finset (Fin (2*k+1)) := Finset.Iio ⟨k, by omega⟩
  let a := bᶜ
  have hbcard : b.card = k := Fin.card_Iio _
  have hacard : a.card = k+1 := by
    have hh := Finset.card_compl_add_card b
    rw [hbcard, Fintype.card_fin] at hh
    change a.card + k = _ at hh
    omega
  have bm (x : Fin (2*k+1)) : x ∈ b ↔ x.val < k := Finset.mem_Iio
  have am (x : Fin (2*k+1)) : x ∈ a ↔ k ≤ x.val := by
    simp [a, bm, not_lt]
  have hneighbor (s : Finset (Fin (2*k+1))) (x y : Fin (2*k+1))
      (hy : y ∈ s) (hxy : x.val+1 = y.val ∨ y.val+1 = x.val) :
        1 ≤ inducedDegree (cycleChord k) s x := by
    unfold inducedDegree
    apply Nat.succ_le_of_lt
    rw [Finset.card_pos]
    refine ⟨y, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
    change cycleChordAdj k x y
    refine ⟨?_, ?_⟩
    · intro h
      subst y
      omega
    · rcases hxy with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have hxa : x ∈ a := hx
    have hv := (am x).1 hxa
    have hlt := x.isLt
    have h1 : 1 ≤ inducedDegree (cycleChord k) a x := by
      by_cases h : x.val = k
      · let y : Fin (2*k+1) := ⟨x.val+1, by omega⟩
        exact hneighbor a x y ((am y).2 (by change k ≤ x.val+1; omega)) (Or.inl rfl)
      · let y : Fin (2*k+1) := ⟨x.val-1, by omega⟩
        exact hneighbor a x y ((am y).2 (by change k ≤ x.val-1; omega))
          (Or.inr (by change x.val-1+1 = x.val; omega))
    have he := inducedDegree_compl_add (cycleChord k) a x hxa
    rw [hacard] at he
    change inducedDegree (familyGraph k) a x ≤ k - 1
    change _ + inducedDegree (familyGraph k) a x = _ at he
    omega
  · intro x hx
    have hv := (bm x).1 hx
    have h1 : 1 ≤ inducedDegree (cycleChord k) b x := by
      by_cases h : x.val = 0
      · let y : Fin (2*k+1) := ⟨1, by omega⟩
        exact hneighbor b x y ((bm y).2 (by change 1 < k; omega))
          (Or.inl (by change x.val+1 = 1; omega))
      · let y : Fin (2*k+1) := ⟨x.val-1, by omega⟩
        exact hneighbor b x y ((bm y).2 (by change x.val-1 < k; omega))
          (Or.inr (by change x.val-1+1 = x.val; omega))
    have he := inducedDegree_compl_add (cycleChord k) b x hx
    rw [hbcard] at he
    change _ + inducedDegree (familyGraph k) b x = _ at he
    omega

end DoubledGraphs
