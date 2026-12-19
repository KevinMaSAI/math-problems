import MathProblems.TernarySixPalindromes.OptimalGeneral
import MathProblems.TernarySixPalindromes.OptimalCounterexamples

namespace TernarySixPalindromes

/-- This guarantee does not prescribe the length of the square root. -/
def ArbitraryGuarantee (C N : ℕ) : Prop :=
  ∀ W : Word, N ≤ W.length → NineFourthFree W → AtMostSixPalindromes W →
    ∃ U : Word, HasSquareRoot W U ∧ W.length < C * U.length

/-- Search for squares with root lengths between one and four. -/
private def hasSquareEight (w : Word) : Bool :=
  [1, 2, 3, 4].any fun p =>
    (List.range w.length).any fun i =>
      let v := (w.drop i).take (p + p)
      let u := v.take p
      decide (0 < u.length) && (v == u ++ u)

private theorem hasSquareEight_sound {w : Word} (h : hasSquareEight w = true) :
    ∃ U : Word, HasSquareRoot w U := by
  unfold hasSquareEight at h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  obtain ⟨hl, he⟩ := hi
  let v := (w.drop i).take (p + p)
  let u := v.take p
  change 0 < u.length at hl
  change v = u ++ u at he
  refine ⟨u, List.length_pos_iff.mp hl, ?_⟩
  rw [← he]
  exact factor_slice i (p + p) w

private def palindromeListEight (w : Word) : Finset Word :=
  let vs := (List.range 9).flatMap fun n =>
    (List.range (w.length + 1 - n)).map fun i => (w.drop i).take n
  (vs.filter fun v => v.reverse == v).toFinset

private theorem palindromeListEight_bound {w : Word} (hp : AtMostSixPalindromes w) :
    (palindromeListEight w).card ≤ 6 := by
  have hs : (↑(palindromeListEight w) : Set Word) ⊆ PalindromicFactors w := by
    intro v hv
    simp only [Finset.mem_coe, palindromeListEight, List.mem_toFinset,
      List.mem_filter, List.mem_flatMap, List.mem_map, beq_iff_eq] at hv
    obtain ⟨⟨n, _, i, _, rfl⟩, hpal⟩ := hv
    exact ⟨factor_slice i n w, hpal⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hs hp.1).trans hp.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem frontier_eight_arbitrary :
    (OptimalThresholdSearch.frontier 8).all (fun w =>
      hasSquareEight w || decide (6 < (palindromeListEight w).card)) = true := by
  rw [OptimalThresholdSearch.frontier_eight_list]
  decide +kernel

/-- Every admissible eight-letter word contains a nonempty square. -/
theorem arbitrary_square_of_length_eight (W : Word) (hl : W.length = 8)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U := by
  by_contra hn
  have hbad : ¬ ∃ U : Word, HasSquareRoot W U ∧
      (U.length = 1 ∨ U.length = 3 ∨ U.length = 5) := by
    rintro ⟨u, hu, _⟩
    exact hn ⟨u, hu⟩
  have hm := OptimalThresholdSearch.mem_frontier W hf hp hbad 8 (by omega)
  rw [List.take_of_length_le (show W.length ≤ 8 by omega)] at hm
  have ht := List.all_eq_true.mp frontier_eight_arbitrary W hm
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
  exact ht.elim (fun hs => hn (hasSquareEight_sound hs))
    (fun hs => (Nat.not_lt_of_ge (palindromeListEight_bound hp)) hs)

/-- The central factor of the nine-letter witness, now with no square at all. -/
def W7 : Word := [1, 0, 1, 2, 0, 1, 0]

theorem w7_length : W7.length = 7 := by decide

private theorem w7_factor_w9 : IsFactor W7 W9 :=
  ⟨[0], [1], rfl⟩

theorem w7_free : NineFourthFree W7 := w9_free.factor w7_factor_w9

theorem w7_six : AtMostSixPalindromes W7 := w9_six.factor w7_factor_w9

private theorem w7_no_length_two (a b : Letter) :
    ([a, b, a, b] : Word).isInfixOf_internal W7 = false := by
  have hcases (c : Letter) : c = 0 ∨ c = 1 ∨ c = 2 := by
    have hc := c.isLt
    have hv : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hv with hv | hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Fin.ext hv))
  rcases hcases a with rfl | rfl | rfl <;>
    rcases hcases b with rfl | rfl | rfl <;> decide

theorem w7_square_free : ¬ ∃ U : Word, HasSquareRoot W7 U := by
  rintro ⟨u, hu⟩
  have hl := w9_square_root_length (hu.factor w7_factor_w9)
  have hu2 : ∃ a b : Letter, u = [a, b] := by
    match u with
    | [] => simp at hl
    | [a] => simp at hl
    | a :: b :: t =>
      have h : t = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hl
        omega
      exact ⟨a, b, by rw [h]⟩
  obtain ⟨a, b, rfl⟩ := hu2
  have he := List.isInfixOf_internal_iff_isInfix.mpr hu.2
  change ([a, b, a, b] : Word).isInfixOf_internal W7 = true at he
  have h := w7_no_length_two a b
  rw [he] at h
  cases h

/-- Constant 21 remains valid from length eight when any root length is permitted. -/
theorem arbitrary_guarantee_21_from_8 : ArbitraryGuarantee 21 8 := by
  intro W hL hf hp
  by_cases hn : 10 ≤ W.length
  · obtain ⟨_, U, hu, _, hbound⟩ := proportional_square_21_from_10 W hn hf hp
    exact ⟨U, hu, hbound⟩
  · have hfac := factor_take 8 W
    obtain ⟨U, hu⟩ := arbitrary_square_of_length_eight (W.take 8)
      (List.length_take_of_le hL) (hf.factor hfac) (hp.factor hfac)
    have hpos := List.length_pos_iff.mpr hu.1
    exact ⟨U, hu.factor hfac, by omega⟩

/-- No coefficient can overcome the square-free seven-letter counterexample. -/
theorem not_arbitrary_guarantee_of_le_seven (C N : ℕ) (hN : N ≤ 7) :
    ¬ ArbitraryGuarantee C N := by
  intro h
  obtain ⟨U, hu, _⟩ := h W7 (by rwa [w7_length]) w7_free w7_six
  exact w7_square_free ⟨U, hu⟩

theorem arbitrary_guarantee_21_iff (N : ℕ) : ArbitraryGuarantee 21 N ↔ 8 ≤ N := by
  constructor
  · intro h
    by_contra hn
    exact not_arbitrary_guarantee_of_le_seven 21 N (by omega) h
  · intro h W hL hf hp
    exact arbitrary_guarantee_21_from_8 W (h.trans hL) hf hp

theorem minimum_arbitrary_starting_length_21 :
    IsLeast {N : ℕ | ArbitraryGuarantee 21 N} 8 :=
  ⟨arbitrary_guarantee_21_from_8, fun N hN => (arbitrary_guarantee_21_iff N).mp hN⟩

end TernarySixPalindromes
