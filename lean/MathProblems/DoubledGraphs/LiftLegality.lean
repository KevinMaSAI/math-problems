import MathProblems.DoubledGraphs.DegreeFormulas

/-! Degree bound, color legality and the next available complement interfaces. -/

namespace DoubledGraphs

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable (C : Coloring G) (u v : V)

theorem liftBlue_old_caps (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hcard : 3 ≤ Fintype.card V) (x : V) :
    (liftBlue C u v).red (.inl x) ≤ 2 * Fintype.card V - 2 ∧
    (liftBlue C u v).blue (.inl x) ≤ 2 * Fintype.card V - 2 := by
  rw [liftBlue_red_old, liftBlue_blue_old C u v hne hn]
  have hs := C.red_add_blue x
  specialize hcap x
  constructor <;> omega

include C in
theorem liftBlue_degree_cap (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hcard : 3 ≤ Fintype.card V)
    (X : V ⊕ Fin 4) :
    (liftGraph G u v).degree X ≤ Fintype.card (V ⊕ Fin 4) - 3 := by
  have hs := (liftBlue C u v).red_add_blue X
  rw [liftGraph_card]
  rcases X with x | i
  · rw [liftBlue_red_old, liftBlue_blue_old C u v hne hn] at hs
    have hs0 := C.red_add_blue x
    specialize hcap x
    omega
  · rw [liftBlue_red_new, liftBlue_blue_new] at hs
    fin_cases i <;> norm_num [freshRed, freshBlue] at hs <;> omega

private theorem liftBlue_legal_cross
    (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hcard : 3 ≤ Fintype.card V)
    (x : V) (i : Fin 4) :
    (0 < (liftBlue C u v).weight (.inl x) (.inr i) →
      (liftBlue C u v).red (.inl x) ≠ (liftBlue C u v).red (.inr i)) ∧
    ((liftBlue C u v).weight (.inl x) (.inr i) < 2 →
      (liftBlue C u v).blue (.inl x) ≠ (liftBlue C u v).blue (.inr i)) := by
  have hs := liftBlue_old_caps C u v hne hn hcap hcard x
  rw [liftBlue_weight_old_new, liftBlue_red_new, liftBlue_blue_new]
  constructor
  · intro hw he
    fin_cases i
    · contradiction
    · change (liftBlue C u v).red (.inl x) = 2 * Fintype.card V + 2 at he
      exact (Nat.ne_of_lt (by have := hs.1; omega :
        (liftBlue C u v).red (.inl x) < 2 * Fintype.card V + 2)) he
    · change (liftBlue C u v).red (.inl x) = 2 * Fintype.card V + 1 at he
      exact (Nat.ne_of_lt (by have := hs.1; omega :
        (liftBlue C u v).red (.inl x) < 2 * Fintype.card V + 1)) he
    · contradiction
  · intro hw he
    fin_cases i
    all_goals norm_num [liftCrossWeight] at hw
    all_goals norm_num [freshBlue] at he
    all_goals omega

private theorem liftBlue_legal_fresh (hcard : 3 ≤ Fintype.card V)
    (i j : Fin 4) (h : liftFresh i j) :
    (0 < (liftBlue C u v).weight (.inr i) (.inr j) →
      (liftBlue C u v).red (.inr i) ≠ (liftBlue C u v).red (.inr j)) ∧
    ((liftBlue C u v).weight (.inr i) (.inr j) < 2 →
      (liftBlue C u v).blue (.inr i) ≠ (liftBlue C u v).blue (.inr j)) := by
  rw [liftBlue_weight_new_new, liftBlue_red_new, liftBlue_red_new,
    liftBlue_blue_new, liftBlue_blue_new]
  fin_cases i <;> fin_cases j
  all_goals norm_num [liftFresh, link] at h
  all_goals norm_num [liftFreshWeight, freshRed, freshBlue, link]
  all_goals omega

theorem liftBlue_legal (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hcard : 3 ≤ Fintype.card V)
    (hlegal : C.Legal) (hb : C.blue u ≠ C.blue v) :
    (liftBlue C u v).Legal := by
  intro X Y hXY
  rcases X with x | i <;> rcases Y with y | j
  · simp only [liftBlue_weight_old_old, liftBlue_red_old, liftBlue_blue_old C u v hne hn]
    rcases (liftGraph_adj_old G u v x y).mp hXY with hg | hl
    · obtain ⟨hr, hb'⟩ := hlegal hg
      exact ⟨fun h he => hr h (by omega), fun h he => hb' h (by omega)⟩
    · rcases hl.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · subst x
        subst y
        rw [C.off u v hn]
        exact ⟨fun h => by omega, fun _ he => hb (by omega)⟩
      · subst x
        subst y
        rw [C.off v u (fun h => hn h.symm)]
        exact ⟨fun h => by omega, fun _ he => hb (by omega)⟩
  · exact liftBlue_legal_cross C u v hne hn hcap hcard x j
  · obtain ⟨hr, hb'⟩ := liftBlue_legal_cross C u v hne hn hcap hcard y i
    exact ⟨fun h => (hr h).symm, fun h => (hb' h).symm⟩
  · exact liftBlue_legal_fresh C u v hcard i j hXY

theorem liftBlue_path_pairs (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3) (hcard : 3 ≤ Fintype.card V) :
    let D := liftBlue C u v
    D.pair (.inl u) ≠ D.pair (.inr 0) ∧
    D.pair (.inr 0) ≠ D.pair (.inr 1) ∧
    D.pair (.inr 1) ≠ D.pair (.inr 2) ∧
    D.pair (.inr 2) ≠ D.pair (.inr 3) ∧
    D.pair (.inr 3) ≠ D.pair (.inl v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg Prod.snd he
    change (liftBlue C u v).blue (.inl u) = (liftBlue C u v).blue (.inr 0) at h
    rw [liftBlue_blue_first] at h
    have hs := (liftBlue_old_caps C u v hne hn hcap hcard u).2
    omega
  · intro he
    have h := congrArg Prod.fst he
    change (liftBlue C u v).red (.inr 0) = (liftBlue C u v).red (.inr 1) at h
    rw [liftBlue_red_new, liftBlue_red_new] at h
    norm_num [freshRed] at h
  · intro he
    have h := congrArg Prod.fst he
    change (liftBlue C u v).red (.inr 1) = (liftBlue C u v).red (.inr 2) at h
    rw [liftBlue_red_new, liftBlue_red_new] at h
    norm_num [freshRed] at h
  · intro he
    have h := congrArg Prod.snd he
    change (liftBlue C u v).blue (.inr 2) = (liftBlue C u v).blue (.inr 3) at h
    rw [liftBlue_blue_new, liftBlue_blue_last] at h
    norm_num [freshBlue] at h
    omega
  · intro he
    have h := congrArg Prod.snd he
    change (liftBlue C u v).blue (.inr 3) = (liftBlue C u v).blue (.inl v) at h
    rw [liftBlue_blue_last] at h
    have hs := (liftBlue_old_caps C u v hne hn hcap hcard v).2
    omega

end DoubledGraphs
