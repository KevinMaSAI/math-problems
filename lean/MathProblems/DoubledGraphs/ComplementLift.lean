import MathProblems.DoubledGraphs.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

/-! The graph and the explicit (blue closing edge) coloring for the four-vertex lift. -/

namespace DoubledGraphs

open scoped BigOperators

variable {V : Type*}

/-- The two orientations of the unordered pair with ends (u,v). -/
def link {W : Type*} (u v x y : W) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

instance {W : Type*} [DecidableEq W] (u v x y : W) : Decidable (link u v x y) :=
  inferInstanceAs (Decidable ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))

theorem link_symm {W : Type*} {u v x y : W} : link u v x y ↔ link u v y x := by
  unfold link
  tauto

/-- The old-to-fresh incidence rule: only the two path-end links are missing. -/
def liftCross (u v w : V) (i : Fin 4) : Prop :=
  ¬(w = u ∧ i = 0) ∧ ¬(w = v ∧ i = 3)

instance [DecidableEq V] (u v w : V) (i : Fin 4) : Decidable (liftCross u v w i) :=
  inferInstanceAs (Decidable (¬(w = u ∧ i = 0) ∧ ¬(w = v ∧ i = 3)))

/-- The three edges among the fresh vertices. -/
def liftFresh (i j : Fin 4) : Prop :=
  link 0 2 i j ∨ link 1 3 i j ∨ link 0 3 i j

instance (i j : Fin 4) : Decidable (liftFresh i j) :=
  inferInstanceAs (Decidable (link 0 2 i j ∨ link 1 3 i j ∨ link 0 3 i j))

/-- The base graph of the lifted doubled graph. -/
def liftGraph (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Fin 4) where
  Adj
    | .inl x, .inl y => G.Adj x y ∨ (x ≠ y ∧ link u v x y)
    | .inl x, .inr i | .inr i, .inl x => liftCross u v x i
    | .inr i, .inr j => liftFresh i j
  symm.symm := by
    intro X Y h
    rcases X with x | i <;> rcases Y with y | j
    · exact h.elim (fun h => Or.inl h.symm)
        (fun h => Or.inr ⟨h.1.symm, link_symm.mp h.2⟩)
    · exact h
    · exact h
    · exact h.elim (fun h => Or.inl (link_symm.mp h))
        (fun h => h.elim (fun h => Or.inr (Or.inl (link_symm.mp h)))
          (fun h => Or.inr (Or.inr (link_symm.mp h))))
  loopless.irrefl := by
    intro X h
    rcases X with x | i
    · exact h.elim (G.loopless.irrefl x) (fun h => h.1 rfl)
    · exact (show ∀ j : Fin 4, ¬ liftFresh j j by decide) i h

@[simp] theorem liftGraph_adj_old (G : SimpleGraph V) (u v x y : V) :
    (liftGraph G u v).Adj (.inl x) (.inl y) ↔
      G.Adj x y ∨ (x ≠ y ∧ link u v x y) := Iff.rfl

@[simp] theorem liftGraph_adj_old_new (G : SimpleGraph V) (u v x : V) (i : Fin 4) :
    (liftGraph G u v).Adj (.inl x) (.inr i) ↔ liftCross u v x i := Iff.rfl

@[simp] theorem liftGraph_adj_new_old (G : SimpleGraph V) (u v x : V) (i : Fin 4) :
    (liftGraph G u v).Adj (.inr i) (.inl x) ↔ liftCross u v x i := Iff.rfl

@[simp] theorem liftGraph_adj_new (G : SimpleGraph V) (u v : V) (i j : Fin 4) :
    (liftGraph G u v).Adj (.inr i) (.inr j) ↔ liftFresh i j := Iff.rfl

instance liftGraphDecidableAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (u v : V) : DecidableRel (liftGraph G u v).Adj := by
  intro X Y
  rcases X with x | i <;> rcases Y with y | j
  · exact inferInstanceAs (Decidable (G.Adj x y ∨ (x ≠ y ∧ link u v x y)))
  · exact inferInstanceAs (Decidable (liftCross u v x j))
  · exact inferInstanceAs (Decidable (liftCross u v y i))
  · exact inferInstanceAs (Decidable (liftFresh i j))

/-- Adjacency after replacing the old complement edge by a five-edge path. -/
def pathReplacementAdj (G : SimpleGraph V) (u v : V) :
    V ⊕ Fin 4 → V ⊕ Fin 4 → Prop
  | .inl x, .inl y => Gᶜ.Adj x y ∧ ¬ link u v x y
  | .inl x, .inr i | .inr i, .inl x => (x = u ∧ i = 0) ∨ (x = v ∧ i = 3)
  | .inr i, .inr j => link 0 1 i j ∨ link 1 2 i j ∨ link 2 3 i j

theorem liftGraph_compl_adj (G : SimpleGraph V) (u v : V) (X Y : V ⊕ Fin 4) :
    (liftGraph G u v)ᶜ.Adj X Y ↔ pathReplacementAdj G u v X Y := by
  rcases X with x | i <;> rcases Y with y | j
  · simp only [SimpleGraph.compl_adj, liftGraph_adj_old, pathReplacementAdj, ne_eq, Sum.inl.injEq]
    tauto
  · simp only [SimpleGraph.compl_adj, liftGraph_adj_old_new, pathReplacementAdj,
      liftCross]
    tauto
  · simp only [SimpleGraph.compl_adj, liftGraph_adj_new_old, pathReplacementAdj,
      liftCross]
    tauto
  · simp only [SimpleGraph.compl_adj, liftGraph_adj_new, pathReplacementAdj, ne_eq, Sum.inr.injEq]
    exact (show ∀ i j : Fin 4, (i ≠ j ∧ ¬ liftFresh i j) ↔
      link 0 1 i j ∨ link 1 2 i j ∨ link 2 3 i j by decide) i j

@[simp] theorem liftGraph_card [Fintype V] :
    Fintype.card (V ⊕ Fin 4) = Fintype.card V + 4 := by simp

/-- Red weights on the old-to-fresh edges. -/
def liftCrossWeight (i : Fin 4) : ℕ := if i = 1 ∨ i = 2 then 2 else 0

/-- Red weights on the three edges among the fresh vertices (zero elsewhere). -/
def liftFreshWeight (i j : Fin 4) : ℕ :=
  if link 0 2 i j then 1 else if link 1 3 i j then 2 else 0

/-- The explicit lift using a blue edge for the old nonedge joining the path ends. -/
def liftBlue {G : SimpleGraph V} (C : Coloring G) (u v : V) : Coloring (liftGraph G u v) where
  weight
    | .inl x, .inl y => C.weight x y
    | .inl _, .inr i | .inr i, .inl _ => liftCrossWeight i
    | .inr i, .inr j => liftFreshWeight i j
  symm := by
    intro X Y
    rcases X with x | i <;> rcases Y with y | j
    · exact C.symm x y
    · rfl
    · rfl
    · exact (show ∀ i j : Fin 4, liftFreshWeight i j = liftFreshWeight j i by decide) i j
  le_two := by
    intro X Y
    rcases X with x | i <;> rcases Y with y | j
    · exact C.le_two x y
    · change liftCrossWeight j ≤ 2
      unfold liftCrossWeight; split <;> decide
    · change liftCrossWeight i ≤ 2
      unfold liftCrossWeight; split <;> decide
    · exact (show ∀ i j : Fin 4, liftFreshWeight i j ≤ 2 by decide) i j
  off := by
    intro X Y h
    rcases X with x | i <;> rcases Y with y | j
    · exact C.off x y (fun hG => h (Or.inl hG))
    · change liftCrossWeight j = 0
      change ¬ liftCross u v x j at h
      fin_cases j <;> simp [liftCrossWeight, liftCross] at *
    · change liftCrossWeight i = 0
      change ¬ liftCross u v y i at h
      fin_cases i <;> simp [liftCrossWeight, liftCross] at *
    · exact (show ∀ i j : Fin 4, ¬ liftFresh i j → liftFreshWeight i j = 0 by decide) i j h

@[simp] theorem liftBlue_weight_old_old {G : SimpleGraph V} (C : Coloring G) (u v x y : V) :
    (liftBlue C u v).weight (.inl x) (.inl y) = C.weight x y := rfl

@[simp] theorem liftBlue_weight_old_new {G : SimpleGraph V} (C : Coloring G) (u v x : V)
    (i : Fin 4) : (liftBlue C u v).weight (.inl x) (.inr i) = liftCrossWeight i := rfl

@[simp] theorem liftBlue_weight_new_old {G : SimpleGraph V} (C : Coloring G) (u v x : V)
    (i : Fin 4) : (liftBlue C u v).weight (.inr i) (.inl x) = liftCrossWeight i := rfl

@[simp] theorem liftBlue_weight_new_new {G : SimpleGraph V} (C : Coloring G) (u v : V)
    (i j : Fin 4) : (liftBlue C u v).weight (.inr i) (.inr j) = liftFreshWeight i j := rfl

end DoubledGraphs
