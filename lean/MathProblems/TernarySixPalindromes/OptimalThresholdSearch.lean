import MathProblems.TernarySixPalindromes.CertificateCheck

namespace TernarySixPalindromes.OptimalThresholdSearch

-- These elementary filters follow CertificateCheck; local definitions keep its public interface unchanged.
private def letters : List (Fin 3) := [0, 1, 2]

private theorem mem_letters (a : Fin 3) : a ∈ letters := by
  have ha : a.val < 3 := a.isLt
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h with h | h | h
  · have he : a = 0 := Fin.ext h
    rw [he]
    decide
  · have he : a = 1 := Fin.ext h
    rw [he]
    decide
  · have he : a = 2 := Fin.ext h
    rw [he]
    decide

/-- Factors at all possible starting positions and of a fixed exact length. -/
private def pieces (w : Word) (n : ℕ) : List Word :=
  (List.range (w.length + 1 - n)).map fun i => (w.drop i).take n

private theorem piece_infix {w v : Word} {n : ℕ} (hv : v ∈ pieces w n) :
    IsFactor v w := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact factor_slice i n w

private def smallPalindromes (w : Word) : Finset Word :=
  (((List.range 6).flatMap (pieces w)).filter (fun v => v.reverse == v)).toFinset

private theorem smallPalindromes_subset (w : Word) :
    (↑(smallPalindromes w) : Set Word) ⊆ PalindromicFactors w := by
  intro v hv
  simp only [Finset.mem_coe, smallPalindromes, List.mem_toFinset, List.mem_filter,
    List.mem_flatMap, beq_iff_eq] at hv
  obtain ⟨⟨n, _, hn⟩, hr⟩ := hv
  exact ⟨piece_infix hn, hr⟩

private theorem smallPalindromes_bound {w : Word} (hw : AtMostSixPalindromes w) :
    (smallPalindromes w).card ≤ 6 := by
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (smallPalindromes_subset w) hw.1).trans hw.2

private def periodTest (v : Word) (p : ℕ) : Bool :=
  (List.range (v.length - p)).all fun i => v[i]? == v[i+p]?

private theorem periodTest_sound {v : Word} {p : ℕ} (h : periodTest v p = true) :
    v.HasPeriod p := by
  simpa only [periodTest, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.hasPeriod_iff_getElem?] using h

private def periodWindows : List (ℕ × ℕ) := [(1,3), (2,5), (3,7), (4,9), (5,12)]

private theorem periodWindows_bounds {p n : ℕ} (h : (p,n) ∈ periodWindows) :
    0 < p ∧ 9*p ≤ 4*n := by
  simp only [periodWindows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

private def forbiddenSuffix (w : Word) : Bool :=
  periodWindows.any (fun (p,n) =>
    decide (n ≤ w.length) && periodTest (w.drop (w.length - n)) p)

private theorem forbiddenSuffix_false {w : Word} (hw : NineFourthFree w) :
    forbiddenSuffix w = false := by
  by_contra hn
  have h : forbiddenSuffix w = true := Bool.eq_true_of_ne_false hn
  unfold forbiddenSuffix at h
  obtain ⟨⟨p,n⟩, hpn, htest⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at htest
  obtain ⟨hlen, hperiod⟩ := htest
  have hnle : n ≤ w.length := of_decide_eq_true hlen
  have hi : IsFactor (w.drop (w.length - n)) w :=
    factor_drop _ _
  have he := hw _ hi p (periodWindows_bounds hpn).1 (periodTest_sound hperiod)
  have hn' : (w.drop (w.length - n)).length = n := by
    simp only [List.length_drop]
    omega
  rw [hn'] at he
  exact (not_lt_of_ge (periodWindows_bounds hpn).2) he


/-- Executable check for a square whose root has a given length. -/
private def squareTest (w : Word) (p : ℕ) : Bool :=
  (pieces w (p+p)).any fun v =>
    let u := v.take p
    decide (u.length = p) && (v == u ++ u)

private theorem squareTest_sound {w : Word} {p : ℕ} (hp : 0 < p)
    (h : squareTest w p = true) :
    ∃ u, HasSquareRoot w u ∧ u.length = p := by
  obtain ⟨v, hv, ht⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨hlen, he⟩ := ht
  refine ⟨v.take p, ⟨?_, ?_⟩, hlen⟩
  · intro hnil
    simp [hnil] at hlen
    omega
  · rw [← he]
    exact piece_infix hv

private def hasSmallSquare (w : Word) : Bool :=
  (squareTest w 1 || squareTest w 3) || squareTest w 5

private def HasSmallSquare (w : Word) : Prop :=
  ∃ U : Word, HasSquareRoot w U ∧ (U.length = 1 ∨ U.length = 3 ∨ U.length = 5)

private theorem hasSmallSquare_sound {w : Word} (h : hasSmallSquare w = true) :
    HasSmallSquare w := by
  simp only [hasSmallSquare, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨u, hu, hl⟩ := squareTest_sound (by decide : 0 < 1) h
    exact ⟨u, hu, Or.inl hl⟩
  · obtain ⟨u, hu, hl⟩ := squareTest_sound (by decide : 0 < 3) h
    exact ⟨u, hu, Or.inr (Or.inl hl)⟩
  · obtain ⟨u, hu, hl⟩ := squareTest_sound (by decide : 0 < 5) h
    exact ⟨u, hu, Or.inr (Or.inr hl)⟩

private theorem hasSmallSquare_factor {u w : Word} (hq : HasSmallSquare u)
    (hf : IsFactor u w) : HasSmallSquare w := by
  obtain ⟨v, hv, hl⟩ := hq
  exact ⟨v, hv.factor hf, hl⟩

private def survives (w : Word) : Bool :=
  !hasSmallSquare w && decide ((smallPalindromes w).card ≤ 6) && !forbiddenSuffix w

private theorem survives_of_bad {w : Word} (hf : NineFourthFree w)
    (hp : AtMostSixPalindromes w) (hb : ¬HasSmallSquare w) : survives w = true := by
  have hg : hasSmallSquare w = false := by
    cases he : hasSmallSquare w
    · rfl
    · exact False.elim (hb (hasSmallSquare_sound he))
  simp [survives, hg, smallPalindromes_bound hp, forbiddenSuffix_false hf]

/-- One step in the complete search of possible prefixes of a counterexample. -/
def step (ws : List Word) : List Word :=
  (ws.flatMap (fun w => letters.map (fun a => w ++ [a]))).filter survives

theorem step_append (xs ys : List Word) :
    step (xs ++ ys) = step xs ++ step ys := by
  simp [step, List.flatMap_append, List.filter_append]

@[simp] theorem step_nil : step [] = [] := rfl

def frontier : ℕ → List Word
  | 0 => [[]]
  | n + 1 => step (frontier n)

/-- The tests only exclude prefixes for which one of the required hypotheses is impossible. -/
theorem mem_frontier (w : Word) (hf : NineFourthFree w)
    (hp : AtMostSixPalindromes w)
    (hb : ¬ ∃ U : Word, HasSquareRoot w U ∧ (U.length = 1 ∨ U.length = 3 ∨ U.length = 5)) :
    ∀ n ≤ w.length, w.take n ∈ frontier n := by
  intro n
  induction n with
  | zero => simp [frontier]
  | succ n ih =>
    intro hn
    have hfac := factor_take (n+1) w
    have hbad : ¬HasSmallSquare (w.take (n+1)) :=
      fun hh => hb (hasSmallSquare_factor hh hfac)
    rw [frontier, step, List.mem_filter]
    refine ⟨?_, survives_of_bad (hf.factor hfac) (hp.factor hfac) hbad⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.take n, ih (by omega), List.mem_map.mpr ?_⟩
    have hlt : n < w.length := by omega
    exact ⟨w[n], mem_letters _, (List.take_succ_eq_append_getElem hlt).symm⟩

end TernarySixPalindromes.OptimalThresholdSearch
