import MathProblems.DoubledGraphs.CycleChord
import MathProblems.DoubledGraphs.Basic
import Mathlib.Data.Fin.VecNotation

namespace DoubledGraphs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Order the endpoints to use one table entry per undirected edge. -/
def orderedLabels (x y : ℕ) : ℕ × ℕ := (min x y, max x y)

private def w5 (x y : Fin 5) : ℕ :=
  match orderedLabels x.val y.val with
  | (0, 3) | (1, 3) => 2
  | _ => 0

private def w7 (x y : Fin 7) : ℕ :=
  match orderedLabels x.val y.val with
  | (0, 3) | (0, 4) | (0, 5) | (2, 5) => 2
  | (3, 5) | (4, 6) => 1
  | _ => 0

/-- The five-vertex base: the actual edges are 03, 13, 14 and 24. -/
def base2 : Coloring (familyGraph 2) where
  weight := w5
  symm := by decide +kernel
  le_two := by decide +kernel
  off := by decide +kernel

/-- The seven-vertex base used in the manuscript. -/
def base3 : Coloring (familyGraph 3) where
  weight := w7
  symm := by decide +kernel
  le_two := by decide +kernel
  off := by decide +kernel

theorem base2_edges : ∀ x y : Fin 5, (familyGraph 2).Adj x y ↔
    orderedLabels x.val y.val ∈ ([(0, 3), (1, 3), (1, 4), (2, 4)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem base3_edges : ∀ x y : Fin 7, (familyGraph 3).Adj x y ↔
    orderedLabels x.val y.val ∈ ([(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5),
      (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)] : List (ℕ × ℕ)) := by
  decide +kernel

theorem base2_weights :
    [base2.weight 0 3, base2.weight 1 3, base2.weight 1 4, base2.weight 2 4] =
      [2, 2, 0, 0] := by decide +kernel

theorem base3_weights :
    [base3.weight 0 3, base3.weight 0 4, base3.weight 0 5, base3.weight 1 3,
      base3.weight 1 4, base3.weight 1 5, base3.weight 1 6, base3.weight 2 4,
      base3.weight 2 5, base3.weight 2 6, base3.weight 3 5, base3.weight 3 6,
      base3.weight 4 6] =
      [2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1] := by decide +kernel

theorem base2_red_degrees : ∀ x : Fin 5, base2.red x = (![2, 2, 0, 4, 0] : Fin 5 → ℕ) x := by
  decide +kernel

theorem base2_blue_degrees : ∀ x : Fin 5, base2.blue x = (![0, 2, 2, 0, 4] : Fin 5 → ℕ) x := by
  decide +kernel

theorem base3_red_degrees : ∀ x : Fin 7, base3.red x = (![6, 0, 2, 3, 3, 5, 1] : Fin 7 → ℕ) x := by
  decide +kernel

theorem base3_blue_degrees : ∀ x : Fin 7, base3.blue x = (![0, 8, 4, 5, 5, 3, 7] : Fin 7 → ℕ) x := by
  decide +kernel

theorem base2_legal : base2.Legal := by
  show ∀ ⦃x y : Fin 5⦄, (familyGraph 2).Adj x y →
    (0 < base2.weight x y → base2.red x ≠ base2.red y) ∧
    (base2.weight x y < 2 → base2.blue x ≠ base2.blue y)
  decide +kernel

theorem base3_legal : base3.Legal := by
  show ∀ ⦃x y : Fin 7⦄, (familyGraph 3).Adj x y →
    (0 < base3.weight x y → base3.red x ≠ base3.red y) ∧
    (base3.weight x y < 2 → base3.blue x ≠ base3.blue y)
  decide +kernel

theorem base2_closing_blue_ne : base2.blue (closingLast 2) ≠ base2.blue 0 := by
  rw [base2_blue_degrees, base2_blue_degrees]
  decide +kernel

theorem base3_closing_blue_ne : base3.blue (closingLast 3) ≠ base3.blue 0 := by
  rw [base3_blue_degrees, base3_blue_degrees]
  decide +kernel

theorem base2_exists : ∃ C : Coloring (familyGraph 2), C.Legal ∧ C.blue (closingLast 2) ≠ C.blue 0 :=
  ⟨base2, base2_legal, base2_closing_blue_ne⟩

theorem base3_exists : ∃ C : Coloring (familyGraph 3), C.Legal ∧ C.blue (closingLast 3) ≠ C.blue 0 :=
  ⟨base3, base3_legal, base3_closing_blue_ne⟩

private def c5Adj (x y : Fin 5) : Prop :=
  orderedLabels x.val y.val ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)] : List (ℕ × ℕ))

private instance : DecidableRel c5Adj := fun x y => by
  unfold c5Adj
  infer_instance

/-- The standard five-cycle with the cyclic order 0, 1, 2, 3, 4. -/
def exampleCycle5 : SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := by
    constructor
    show ∀ ⦃x y : Fin 5⦄, c5Adj x y → c5Adj y x
    decide +kernel
  loopless := by
    constructor
    show ∀ x : Fin 5, ¬ c5Adj x x
    decide +kernel

instance : DecidableRel exampleCycle5.Adj := inferInstanceAs (DecidableRel c5Adj)

private def wCycle5 (x y : Fin 5) : ℕ :=
  match orderedLabels x.val y.val with
  | (2, 3) | (3, 4) => 1
  | (0, 4) => 2
  | _ => 0

/-- Cyclic weights 0, 0, 1, 1, 2. -/
def obstructionCycle5 : Coloring exampleCycle5 where
  weight := wCycle5
  symm := by decide +kernel
  le_two := by decide +kernel
  off := by decide +kernel

theorem obstructionCycle5_weights :
    [obstructionCycle5.weight 0 1, obstructionCycle5.weight 1 2,
      obstructionCycle5.weight 2 3, obstructionCycle5.weight 3 4,
      obstructionCycle5.weight 4 0] = [0, 0, 1, 1, 2] := by
  decide +kernel

theorem obstructionCycle5_red_degrees :
    ∀ x : Fin 5, obstructionCycle5.red x = (![2, 0, 1, 2, 3] : Fin 5 → ℕ) x := by
  decide +kernel

theorem obstructionCycle5_blue_degrees :
    ∀ x : Fin 5, obstructionCycle5.blue x = (![2, 4, 3, 2, 1] : Fin 5 → ℕ) x := by
  decide +kernel

theorem obstructionCycle5_legal : obstructionCycle5.Legal := by
  show ∀ ⦃x y : Fin 5⦄, exampleCycle5.Adj x y →
    (0 < obstructionCycle5.weight x y → obstructionCycle5.red x ≠ obstructionCycle5.red y) ∧
    (obstructionCycle5.weight x y < 2 → obstructionCycle5.blue x ≠ obstructionCycle5.blue y)
  decide +kernel

theorem obstructionCycle5_equal_interface :
    ¬ exampleCycle5.Adj 0 3 ∧ obstructionCycle5.pair 0 = obstructionCycle5.pair 3 := by
  decide +kernel

end DoubledGraphs
