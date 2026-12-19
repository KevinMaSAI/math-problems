import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Tauto

namespace DoubledGraphs

/-- The cycle on the labels 0 through 2k, with the added chord between 0 and 2. -/
def cycleChordAdj (k : ℕ) (x y : Fin (2*k+1)) : Prop :=
  x ≠ y ∧ (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 2*k ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = 2*k) ∨
    (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0))

instance (k : ℕ) : DecidableRel (cycleChordAdj k) := by
  intro x y
  unfold cycleChordAdj
  infer_instance

def cycleChord (k : ℕ) : SimpleGraph (Fin (2*k+1)) where
  Adj := cycleChordAdj k
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    have hcases := h.2
    tauto
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

instance (k : ℕ) : DecidableRel (cycleChord k).Adj :=
  inferInstanceAs (DecidableRel (cycleChordAdj k))

def familyGraph (k : ℕ) : SimpleGraph (Fin (2*k+1)) := (cycleChord k)ᶜ

instance (k : ℕ) : DecidableRel (familyGraph k).Adj :=
  inferInstanceAs (DecidableRel ((cycleChord k)ᶜ).Adj)

theorem familyGraph_adj {k : ℕ} {x y : Fin (2*k+1)} :
    (familyGraph k).Adj x y ↔ x ≠ y ∧ ¬ cycleChordAdj k x y := by
  change ((cycleChord k)ᶜ).Adj x y ↔ _
  exact SimpleGraph.compl_adj _ _ _

/-- The last vertex, i.e. the closing edge's first endpoint. -/
def closingLast (k : ℕ) : Fin (2*k+1) := ⟨2*k, by omega⟩

@[simp] theorem closingLast_val (k : ℕ) : (closingLast k).val = 2*k := rfl

@[simp] theorem label_zero_val (k : ℕ) : (0 : Fin (2*k+1)).val = 0 := by
  simp

theorem closingLast_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    closingLast k ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem family_closing_nonadj {k : ℕ} (hk : 2 ≤ k) :
    ¬ (familyGraph k).Adj (closingLast k) 0 := by
  intro h
  exact (familyGraph_adj.mp h).2 ⟨closingLast_ne_zero hk, by simp⟩

/-- The successor on the cyclic list of labels. -/
def cycleSucc {k : ℕ} (x : Fin (2*k+1)) : Fin (2*k+1) :=
  ⟨if x.val = 2*k then 0 else x.val + 1, by
    have := x.isLt
    split <;> omega⟩

/-- The predecessor on the cyclic list of labels. -/
def cyclePred {k : ℕ} (x : Fin (2*k+1)) : Fin (2*k+1) :=
  ⟨if x.val = 0 then 2*k else x.val - 1, by
    have := x.isLt
    split <;> omega⟩

/-- The chord's other endpoint when the input is a chord endpoint. -/
def chordPartner {k : ℕ} (hk : 2 ≤ k) (x : Fin (2*k+1)) :
    Fin (2*k+1) :=
  ⟨if x.val = 0 then 2 else 0, by split <;> omega⟩

theorem cycleChord_adj_iff_neighbors {k : ℕ} (hk : 2 ≤ k)
    (x y : Fin (2*k+1)) :
    (cycleChord k).Adj x y ↔
      y = cycleSucc x ∨ y = cyclePred x ∨
        ((x.val = 0 ∨ x.val = 2) ∧ y = chordPartner hk x) := by
  change cycleChordAdj k x y ↔ _
  simp only [cycleChordAdj, cycleSucc, cyclePred, chordPartner, ne_eq, Fin.ext_iff]
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> omega

theorem cycleChord_degree {k : ℕ} (hk : 2 ≤ k) (x : Fin (2*k+1)) :
    (cycleChord k).degree x = if x.val = 0 ∨ x.val = 2 then 3 else 2 := by
  classical
  have hp : cycleSucc x ≠ cyclePred x := by
    simp only [cycleSucc, cyclePred, ne_eq, Fin.ext_iff]
    have := x.isLt
    split_ifs <;> omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h
  · have hq : chordPartner hk x ≠ cycleSucc x := by
      intro heq
      have hv := congrArg Fin.val heq
      change (if x.val = 0 then 2 else 0) =
        (if x.val = 2*k then 0 else x.val + 1) at hv
      have := x.isLt
      split_ifs at hv <;> omega
    have hr : chordPartner hk x ≠ cyclePred x := by
      intro heq
      have hv := congrArg Fin.val heq
      change (if x.val = 0 then 2 else 0) =
        (if x.val = 0 then 2*k else x.val - 1) at hv
      have := x.isLt
      split_ifs at hv <;> omega
    have he : (cycleChord k).neighborFinset x =
        {chordPartner hk x, cycleSucc x, cyclePred x} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, cycleChord_adj_iff_neighbors hk,
        Finset.mem_insert, Finset.mem_singleton, h, true_and]
      tauto
    rw [he]
    calc
      _ = ({cycleSucc x, cyclePred x} : Finset _).card + 1 := by
        apply Finset.card_insert_of_notMem
        simp [hq, hr]
      _ = 3 := by
        rw [Finset.card_insert_of_notMem (by simpa using hp)]
        simp
  · have he : (cycleChord k).neighborFinset x = {cycleSucc x, cyclePred x} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, cycleChord_adj_iff_neighbors hk,
        Finset.mem_insert, Finset.mem_singleton, h, false_and, or_false]
    rw [he, Finset.card_insert_of_notMem (by simpa using hp)]
    simp

theorem family_degree {k : ℕ} (hk : 2 ≤ k) (x : Fin (2*k+1)) :
    (familyGraph k).degree x = if x.val = 0 ∨ x.val = 2 then 2*k-3 else 2*k-2 := by
  change ((cycleChord k)ᶜ).degree x = _
  rw [SimpleGraph.degree_compl, cycleChord_degree hk]
  simp only [Fintype.card_fin]
  split <;> omega

theorem family_degree_cap {k : ℕ} (hk : 2 ≤ k) (x : Fin (2*k+1)) :
    (familyGraph k).degree x ≤ Fintype.card (Fin (2*k+1)) - 3 := by
  rw [family_degree hk]
  simp only [Fintype.card_fin]
  split <;> omega

theorem family_not_regular {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ d : ℕ, ∀ x : Fin (2*k+1), (familyGraph k).degree x = d := by
  rintro ⟨d, hd⟩
  have ha := hd (0 : Fin (2*k+1))
  have hb := hd ⟨1, by omega⟩
  rw [family_degree hk] at ha hb
  simp at ha hb
  omega


end DoubledGraphs
