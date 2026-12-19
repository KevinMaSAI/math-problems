import MathProblems.TernarySixPalindromes.Basic
import Mathlib.Data.Set.Card

/-! A verified exhaustive search for a bad length-nineteen ternary word.
The search may keep inadmissible prefixes; completeness for counterexamples is what matters. -/

namespace TernarySixPalindromes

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

private def good (w : Word) : Bool :=
  letters.all (fun a => w.contains a) &&
    letters.any (fun a =>
      letters.any (fun b =>
        decide (a ≠ b) && (pieces w 2).contains [a, a] && (pieces w 2).contains [b, b]))

def CatalogueGood (w : Word) : Prop :=
  (∀ a : Fin 3, a ∈ w) ∧
    ∃ a b : Fin 3, a ≠ b ∧ IsFactor [a,a] w ∧ IsFactor [b,b] w

private theorem good_sound {w : Word} (h : good w = true) : CatalogueGood w := by
  simp only [good, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨hs, a, _, b, _, ⟨hab, ha⟩, hb⟩ := h
  exact ⟨fun a => hs a (mem_letters a), a, b, hab, piece_infix ha, piece_infix hb⟩

private theorem catalogueGood_infix {u w : Word}
    (h : CatalogueGood u) (huw : IsFactor u w) : CatalogueGood w := by
  obtain ⟨hs, a, b, hab, ha, hb⟩ := h
  exact ⟨fun c => huw.sublist.subset (hs c), a, b, hab, ha.trans huw, hb.trans huw⟩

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

private def survives (w : Word) : Bool :=
  !good w && decide ((smallPalindromes w).card ≤ 6) && !forbiddenSuffix w

private theorem survives_of_bad {w : Word} (hf : NineFourthFree w)
    (hp : AtMostSixPalindromes w) (hb : ¬CatalogueGood w) : survives w = true := by
  have hg : good w = false := by
    cases he : good w
    · rfl
    · exact False.elim (hb (good_sound he))
  simp [survives, hg, smallPalindromes_bound hp, forbiddenSuffix_false hf]

/-- One transition of the reduced prefix search. -/
def certificateStep (ws : List Word) : List Word :=
  (ws.flatMap (fun w => letters.map (fun a => w ++ [a]))).filter survives

theorem certificateStep_append (xs ys : List Word) :
    certificateStep (xs ++ ys) = certificateStep xs ++ certificateStep ys := by
  simp [certificateStep, List.flatMap_append, List.filter_append]

@[simp] theorem certificateStep_nil : certificateStep [] = [] := rfl

/-- The reduced frontier obtained by performing the stated number of transitions. -/
def certificateFrontier : ℕ → List Word
  | 0 => [[]]
  | n + 1 => certificateStep (certificateFrontier n)

private theorem take_factor {w : Word} (n : ℕ) : IsFactor (w.take n) w :=
  factor_take n w

theorem mem_frontier_of_bad (w : Word) (hf : NineFourthFree w)
    (hp : AtMostSixPalindromes w) (hb : ¬CatalogueGood w) :
    ∀ n ≤ w.length, w.take n ∈ certificateFrontier n := by
  intro n
  induction n with
  | zero => simp [certificateFrontier]
  | succ n ih =>
    intro hn
    have hbad : ¬CatalogueGood (w.take (n+1)) :=
      fun hh => hb (catalogueGood_infix hh (take_factor (n+1)))
    rw [certificateFrontier, certificateStep, List.mem_filter]
    refine ⟨?_, survives_of_bad (hf.factor (take_factor (n+1)))
      (hp.factor (take_factor (n+1))) hbad⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.take n, ih (by omega), List.mem_map.mpr ?_⟩
    have hlt : n < w.length := by omega
    exact ⟨w[n], mem_letters _, (List.take_succ_eq_append_getElem hlt).symm⟩

end TernarySixPalindromes
