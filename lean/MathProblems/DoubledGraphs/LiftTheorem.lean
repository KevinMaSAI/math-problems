import MathProblems.DoubledGraphs.LiftLegality

namespace DoubledGraphs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- The five successive pairs on the path in the complement. -/
def PathPairs (D : Coloring (liftGraph G u v)) : Prop :=
  D.pair (.inl u) ≠ D.pair (.inr 0) ∧
  D.pair (.inr 0) ≠ D.pair (.inr 1) ∧
  D.pair (.inr 1) ≠ D.pair (.inr 2) ∧
  D.pair (.inr 2) ≠ D.pair (.inr 3) ∧
  D.pair (.inr 3) ≠ D.pair (.inl v)

/-- The full D4 complement-path lift, including preservation and the new interfaces. -/
theorem complement_path_lift (C : Coloring G) (u v : V) (hne : u ≠ v)
    (hn : ¬ G.Adj u v) (hcard : 3 ≤ Fintype.card V)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hC : C.Legal)
    (hp : C.pair u ≠ C.pair v) :
    ∃ D : Coloring (liftGraph G u v), D.Legal ∧
      (∀ x y, G.Adj x y → D.weight (.inl x) (.inl y) = C.weight x y) ∧
      (∀ x, D.red (.inl x) = C.red x + 4 ∧ D.blue (.inl x) = C.blue x + 4) ∧
      (∀ x, (liftGraph G u v).degree x ≤ Fintype.card (V ⊕ Fin 4) - 3) ∧
      PathPairs D ∧ Fintype.card (V ⊕ Fin 4) = Fintype.card V + 4 := by
  have hcard' : Fintype.card (V ⊕ Fin 4) = Fintype.card V + 4 := by simp
  have old (A : Coloring G) (x y : V) (hxy : G.Adj x y) :
      (liftBlue A u v).weight (.inl x) (.inl y) = A.weight x y := by
    exact liftBlue_weight_old_old A u v x y
  by_cases hb : C.blue u ≠ C.blue v
  · exact ⟨liftBlue C u v, liftBlue_legal C u v hne hn hcap hcard hC hb,
      old C, fun x => ⟨liftBlue_red_old C u v x, liftBlue_blue_old C u v hne hn x⟩,
      liftBlue_degree_cap C u v hne hn hcap hcard,
      liftBlue_path_pairs C u v hne hn hcap hcard, hcard'⟩
  · have hr : C.red u ≠ C.red v := by
      intro he
      exact hp (Prod.ext he (not_not.mp hb))
    let D := liftBlue C.swap u v
    have hb' : C.swap.blue u ≠ C.swap.blue v := by simpa using hr
    have hD := liftBlue_legal C.swap u v hne hn hcap hcard
      ((C.legal_swap_iff).mpr hC) hb'
    refine ⟨D.swap, (D.legal_swap_iff).mpr hD, ?_, ?_,
      liftBlue_degree_cap C.swap u v hne hn hcap hcard, ?_, hcard'⟩
    · intro x y hxy
      have hxy' : (liftGraph G u v).Adj (.inl x) (.inl y) := by
        exact (liftGraph_adj_old G u v x y).mpr (Or.inl hxy)
      change (if (liftGraph G u v).Adj (.inl x) (.inl y) then
          2 - D.weight (.inl x) (.inl y) else 0) = C.weight x y
      rw [ite_eq_left hxy', show D.weight (.inl x) (.inl y) = C.swap.weight x y from old C.swap x y hxy]
      change 2 - (if G.Adj x y then 2 - C.weight x y else 0) = C.weight x y
      rw [ite_eq_left hxy]
      have := C.le_two x y
      omega
    · intro x
      simpa only [Coloring.swap_red, Coloring.swap_blue] using
        And.intro (liftBlue_blue_old C.swap u v hne hn x) (liftBlue_red_old C.swap u v x)
    · have hs (x y : V ⊕ Fin 4) (h : D.pair x ≠ D.pair y) :
          D.swap.pair x ≠ D.swap.pair y := by
        intro he
        apply h
        simpa only [Coloring.swap_pair, Prod.swap_swap] using congrArg Prod.swap he
      rcases liftBlue_path_pairs C.swap u v hne hn hcap hcard with ⟨a,b,c,d,e⟩
      exact ⟨hs _ _ a, hs _ _ b, hs _ _ c, hs _ _ d, hs _ _ e⟩

end DoubledGraphs
