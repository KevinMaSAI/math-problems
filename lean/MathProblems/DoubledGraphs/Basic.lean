import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Doubled simple graphs are colored by counting the red copies of each edge. -/

open scoped BigOperators

namespace DoubledGraphs

structure Coloring {V : Type*} (G : SimpleGraph V) where
  weight : V → V → ℕ
  symm : ∀ x y, weight x y = weight y x
  le_two : ∀ x y, weight x y ≤ 2
  off : ∀ x y, ¬ G.Adj x y → weight x y = 0

namespace Coloring

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

@[simp] theorem weight_diag (C : Coloring G) (x : V) : C.weight x x = 0 :=
  C.off x x (G.loopless.irrefl x)

def red [Fintype V] (C : Coloring G) (x : V) : ℕ :=
  ∑ y, C.weight x y

def blue [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) : ℕ :=
  ∑ y, if G.Adj x y then 2 - C.weight x y else 0

def pair [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) : ℕ × ℕ :=
  (C.red x, C.blue x)

/-- Each color is compared exactly on the edges on which it is present. -/
def Legal [Fintype V] [DecidableRel G.Adj] (C : Coloring G) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y →
    (0 < C.weight x y → C.red x ≠ C.red y) ∧
    (C.weight x y < 2 → C.blue x ≠ C.blue y)

def swap [DecidableRel G.Adj] (C : Coloring G) : Coloring G where
  weight x y := if G.Adj x y then 2 - C.weight x y else 0
  symm x y := by
    by_cases h : G.Adj x y
    · rw [ite_eq_left h, ite_eq_left h.symm, C.symm x y]
    · rw [ite_eq_right h, ite_eq_right (fun ha => h ha.symm)]
  le_two x y := by split <;> omega
  off x y h := ite_eq_right h

@[simp] theorem swap_red [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) :
    C.swap.red x = C.blue x := rfl

theorem ext_weight {A D : Coloring G} (h : A.weight = D.weight) : A = D := by
  cases A
  cases D
  cases h
  rfl

@[simp] theorem swap_swap [DecidableRel G.Adj] (C : Coloring G) : C.swap.swap = C := by
  apply ext_weight
  funext x y
  change (if G.Adj x y then 2 - (if G.Adj x y then 2 - C.weight x y else 0)
          else 0) = C.weight x y
  by_cases h : G.Adj x y
  · simp only [ite_eq_left h]
    have := C.le_two x y
    omega
  · simpa only [ite_eq_right h] using (C.off x y h).symm

@[simp] theorem swap_blue [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) :
    C.swap.blue x = C.red x := by rw [← swap_red, swap_swap]

@[simp] theorem swap_pair [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) :
    C.swap.pair x = (C.pair x).swap := by simp [pair]

theorem legal_swap_iff [Fintype V] [DecidableRel G.Adj] (C : Coloring G) :
    C.swap.Legal ↔ C.Legal := by
  have aux (D : Coloring G) (hD : D.Legal) : D.swap.Legal := by
    intro x y h
    have hw := D.le_two x y
    have hh := hD h
    constructor
    · intro hpos
      rw [swap_red, swap_red]
      apply hh.2
      change 0 < (if G.Adj x y then 2 - D.weight x y else 0) at hpos
      rw [ite_eq_left h] at hpos
      omega
    · intro hlt
      rw [swap_blue, swap_blue]
      apply hh.1
      change (if G.Adj x y then 2 - D.weight x y else 0) < 2 at hlt
      rw [ite_eq_left h] at hlt
      omega
  exact ⟨fun h => by simpa only [swap_swap] using aux C.swap h, aux C⟩

theorem red_add_blue [Fintype V] [DecidableRel G.Adj] (C : Coloring G) (x : V) :
    C.red x + C.blue x = 2 * G.degree x := by
  classical
  unfold red blue
  rw [← Finset.sum_add_distrib]
  have hterm (y : V) : C.weight x y +
      (if G.Adj x y then 2 - C.weight x y else 0) = if G.Adj x y then 2 else 0 := by
    by_cases h : G.Adj x y
    · simp only [ite_eq_left h]
      have := C.le_two x y
      omega
    · simp [h, C.off x y h]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    simp
  rw [hf]
  rw [Finset.sum_const]
  change G.degree x * 2 = 2 * G.degree x
  exact Nat.mul_comm _ _

/-- Transport a coloring on the same unlabeled graph. -/
def transport (C : Coloring G) (e : G ≃g H) : Coloring H where
  weight x y := C.weight (e.symm x) (e.symm y)
  symm x y := C.symm _ _
  le_two x y := C.le_two _ _
  off x y h := C.off _ _ (fun ho => h (by
    have Hxy := e.map_rel_iff.mpr ho
    simpa using Hxy))

@[simp] theorem transport_red [Fintype V] [Fintype W] (C : Coloring G) (e : G ≃g H)
    (x : V) : (C.transport e).red (e x) = C.red x := by
  unfold red
  trans (∑ y : V, (C.transport e).weight (e x) (e y))
  · symm
    exact e.toEquiv.sum_comp (fun y : W => (C.transport e).weight (e x) y)
  · simp [transport]

@[simp] theorem transport_blue [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (C : Coloring G) (e : G ≃g H)
    (x : V) : (C.transport e).blue (e x) = C.blue x := by
  unfold blue
  trans (∑ y : V, if H.Adj (e x) (e y) then 2 - (C.transport e).weight (e x) (e y) else 0)
  · symm
    exact e.toEquiv.sum_comp (fun y : W =>
      if H.Adj (e x) y then 2 - (C.transport e).weight (e x) y else 0)
  · simp [transport, e.map_rel_iff]

theorem transport_legal [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (C : Coloring G) (e : G ≃g H) (hC : C.Legal) :
    (C.transport e).Legal := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
  obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
  change H.Adj (e x) (e y) at hxy
  change (0 < (C.transport e).weight (e x) (e y) →
      (C.transport e).red (e x) ≠ (C.transport e).red (e y)) ∧
    ((C.transport e).weight (e x) (e y) < 2 →
      (C.transport e).blue (e x) ≠ (C.transport e).blue (e y))
  rw [transport_red C e x, transport_red C e y,
    transport_blue C e x, transport_blue C e y]
  simpa only [transport, RelIso.symm_apply_apply] using hC (e.map_rel_iff.mp hxy)

/-- Equal initial pairs cannot be separated by a common increment.  In particular
an extension with that increment cannot place a legal actual edge between them. -/
theorem equal_pair_blocks_extension [Fintype V] [Fintype W] [DecidableRel G.Adj]
    [DecidableRel H.Adj] (C : Coloring G) (D : Coloring H) {u v : V}
    {U T : W} {r b : ℕ} (h : C.pair u = C.pair v) (hadj : H.Adj U T)
    (hru : D.red U = C.red u + r) (hrv : D.red T = C.red v + r)
    (hbu : D.blue U = C.blue u + b) (hbv : D.blue T = C.blue v + b) :
    ¬ D.Legal := by
  intro hD
  have hr : C.red u = C.red v := congrArg Prod.fst h
  have hb : C.blue u = C.blue v := congrArg Prod.snd h
  have hh := hD hadj
  by_cases hw : 0 < D.weight U T
  · exact hh.1 hw (by rw [hru, hrv, hr])
  · exact hh.2 (by omega) (by rw [hbu, hbv, hb])

end Coloring
end DoubledGraphs
