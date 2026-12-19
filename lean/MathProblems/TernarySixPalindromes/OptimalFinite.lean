import MathProblems.TernarySixPalindromes.Descent
import MathProblems.TernarySixPalindromes.RunStructure
import MathProblems.TernarySixPalindromes.Certificate

namespace TernarySixPalindromes

/-! Kernel-checked searches for the three finite optimal-bound lemmas. -/

private def optFrontier {α : Type} (alphabet : List α) (ok : List α → Bool) :
    ℕ → List (List α)
  | 0 => [[]]
  | k + 1 =>
    ((optFrontier alphabet ok k).flatMap
      (fun w => alphabet.map (fun a => w ++ [a]))).filter ok

private theorem mem_optFrontier {α : Type} {alphabet : List α}
    (hall : ∀ a, a ∈ alphabet) {ok : List α → Bool} {w : List α}
    (h : ∀ k ≤ w.length, ok (w.take k) = true) :
    ∀ k ≤ w.length, w.take k ∈ optFrontier alphabet ok k := by
  intro k
  induction k with
  | zero => simp [optFrontier]
  | succ k ih =>
    intro hk
    rw [optFrontier, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨w.take k, ih (by omega), List.mem_map.mpr ?_⟩, h _ hk⟩
    have hk' : k < w.length := by omega
    exact ⟨w[k], hall _, (List.take_succ_eq_append_getElem hk').symm⟩

private def optSuffix {α : Type} (w : List α) (n : ℕ) : List α :=
  w.drop (w.length - n)

private theorem optSuffix_factor {α : Type} (w : List α) (n : ℕ) :
    IsFactor (optSuffix w n) w := factor_drop _ _

private theorem optSuffix_length {α : Type} {w : List α} {n : ℕ} (h : n ≤ w.length) :
    (optSuffix w n).length = n := by
  simp only [optSuffix, List.length_drop]
  omega

private def optPeriodTest {α : Type} [BEq α] (v : List α) (p : ℕ) : Bool :=
  (List.range (v.length - p)).all fun i => v[i]? == v[i+p]?

private theorem optPeriodTest_sound {α : Type} [BEq α] [LawfulBEq α]
    {v : List α} {p : ℕ} (h : optPeriodTest v p = true) : v.HasPeriod p := by
  simpa only [optPeriodTest, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.hasPeriod_iff_getElem?] using h

private def optBadPeriod {α : Type} [BEq α] (w : List α) (pn : ℕ × ℕ) : Bool :=
  decide (pn.2 ≤ w.length) && optPeriodTest (optSuffix w pn.2) pn.1

private theorem optBadPeriod_sound {α : Type} [BEq α] [LawfulBEq α]
    {w : List α} {p n : ℕ} (h : optBadPeriod w (p,n) = true) :
    ∃ v, IsFactor v w ∧ v.length = n ∧ v.HasPeriod p := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨optSuffix w n, optSuffix_factor w n, optSuffix_length (of_decide_eq_true h₁),
    optPeriodTest_sound h₂⟩

private def optTernaryAlphabet : List Letter := [0,1,2]
private theorem mem_optTernaryAlphabet : ∀ a : Letter, a ∈ optTernaryAlphabet := by
  unfold optTernaryAlphabet
  decide

private def optCycleTest : Word → Bool
  | a :: b :: w =>
    (decide ((a,b) ∈ ([(0,0),(0,1),(1,1),(1,2),(2,0)] : List (Letter × Letter)))) &&
      optCycleTest (b :: w)
  | _ => true

private theorem cyclePair_mem (a b : Letter) (h : CyclePair a b) :
    (a,b) ∈ ([(0,0),(0,1),(1,1),(1,2),(2,0)] : List (Letter × Letter)) := by
  exact ((by unfold CyclePair CycleStep; decide) :
    ∀ a b : Letter, CyclePair a b → (a,b) ∈
      ([(0,0),(0,1),(1,1),(1,2),(2,0)] : List (Letter × Letter))) a b h

private theorem optCycleTest_take (w : Word) (n : ℕ) (h : CyclicRuns w) :
    optCycleTest (w.take n) = true := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => cases w <;> rfl
    | succ n =>
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
      · rfl
      · rfl
      change (decide ((a,b) ∈ ([(0,0),(0,1),(1,1),(1,2),(2,0)] : List (Letter × Letter))) &&
        optCycleTest ((b :: w).take (n+1))) = true
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (cyclePair_mem a b h.1),
        ih (b :: w) h.2⟩

private def optTernaryPeriods : List (ℕ × ℕ) :=
  [(1,3),(2,5),(3,7),(4,9),(5,12),(6,14),(7,16),(8,18)]

private theorem optTernaryPeriods_bounds {p n : ℕ} (h : (p,n) ∈ optTernaryPeriods) :
    0 < p ∧ 9*p ≤ 4*n := by
  simp only [optTernaryPeriods, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

private def optBadSquare (w : Word) (p : ℕ) : Bool :=
  let v := optSuffix w (2*p)
  decide (2*p ≤ w.length) && (v.take p == v.drop p)

private theorem optBadSquare_sound {w : Word} {p : ℕ} (hp : 0 < p)
    (h : optBadSquare w p = true) : ∃ u, HasSquareRoot w u ∧ u.length = p := by
  let v := optSuffix w (2*p)
  change (decide (2*p ≤ w.length) && (v.take p == v.drop p)) = true at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hv : v.length = 2*p := optSuffix_length (of_decide_eq_true h₁)
  have hl : (v.take p).length = p := by
    simp only [List.length_take, hv, Nat.min_eq_left (show p ≤ 2*p by omega)]
  refine ⟨v.take p, ⟨?_, ?_⟩, hl⟩
  · intro he
    rw [he] at hl
    simp at hl
    omega
  · have he : v.take p = v.drop p := beq_iff_eq.mp h₂
    rw [show v.take p ++ v.take p = v from
      calc
        v.take p ++ v.take p = v.take p ++ v.drop p :=
          congrArg (v.take p ++ ·) he
        _ = v := List.take_append_drop p v]
    exact optSuffix_factor w _

private def optTernaryOk (w : Word) : Bool :=
  optCycleTest w && (!(optTernaryPeriods.any (optBadPeriod w))) &&
    (!([3,5].any (optBadSquare w)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem opt_ternary_empty : optFrontier optTernaryAlphabet optTernaryOk 21 = [] := by
  decide

private theorem normalized_square_root_three_or_five {w : Word}
    (hlen : 21 ≤ w.length) (hn : CyclicRuns w) (hf : NineFourthFree w) :
    ∃ u, HasSquareRoot w u ∧ (u.length = 3 ∨ u.length = 5) := by
  by_contra hbad
  have htake (n : ℕ) (hnle : n ≤ w.length) : optTernaryOk (w.take n) = true := by
    have h₁ : optTernaryPeriods.any (optBadPeriod (w.take n)) = false := by
      by_contra hc
      obtain ⟨⟨p,k⟩, hm, ht⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false hc)
      obtain ⟨v, hv, hvl, hp⟩ := optBadPeriod_sound ht
      obtain ⟨ha, hb⟩ := optTernaryPeriods_bounds hm
      have hbound := hf v (hv.trans (factor_take n w)) p ha hp
      omega
    have h₂ : [3,5].any (optBadSquare (w.take n)) = false := by
      by_contra hc
      obtain ⟨p, hm, ht⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false hc)
      have hps : p = 3 ∨ p = 5 := by simpa using hm
      have hpos : 0 < p := by omega
      obtain ⟨u, hu, hul⟩ := optBadSquare_sound hpos ht
      exact hbad ⟨u, hu.factor (factor_take n w), hul.symm ▸ hps⟩
    simp [optTernaryOk, optCycleTest_take w n hn, h₁, h₂]
  have he := mem_optFrontier mem_optTernaryAlphabet htake 21 hlen
  rw [opt_ternary_empty] at he
  exact List.not_mem_nil he

/-- Every admissible word of length at least 21 contains a square of root length 3 or 5. -/
theorem square_root_three_or_five {w : Word} (hlen : 21 ≤ w.length)
    (hf : NineFourthFree w) (hp : AtMostSixPalindromes w) :
    ∃ u, HasSquareRoot w u ∧ (u.length = 3 ∨ u.length = 5) := by
  obtain ⟨e, he⟩ := cyclic_normalization (by omega) hf hp
    (structural_of_length (by omega) hf hp)
  have hlen' : 21 ≤ (w.map e.symm).length := by simpa using hlen
  obtain ⟨u, hu, hul⟩ := normalized_square_root_three_or_five hlen' he (hf.map e.symm)
  have hmap : (w.map e.symm).map e = w := by simp [Function.comp_def]
  refine ⟨u.map e, transport_root e hu ?_, ?_⟩
  · rw [hmap]
  · simpa using hul

private def optBinaryAlphabet : List Bool := [false,true]
private theorem mem_optBinaryAlphabet (b : Bool) : b ∈ optBinaryAlphabet := by
  cases b <;> decide

private def optOddTargets : List BinaryWord :=
  [[false,true,false,true], [true,false,true,false], [true,false,false,true,true,false,false,true]]

private def optEvenTargets : List BinaryWord :=
  [[true,false,true,false], [true,false,false,true,true,false,false,true],
   [false,true,true,false,false,true,true,false]]

private def optMatchSuffix (w v : BinaryWord) : Bool :=
  optSuffix w v.length == v

private def optBinaryOk (targets : List BinaryWord) (periods : List (ℕ × ℕ))
    (w : BinaryWord) : Bool :=
  !((forbiddenBinary ++ targets).any (optMatchSuffix w)) &&
    !(periods.any (optBadPeriod w))

private theorem optBinaryOk_of_bad {z : BinaryWord} {targets : List BinaryWord}
    {periods : List (ℕ × ℕ)} (hf : AvoidsForbidden z)
    (ht : ∀ v ∈ targets, ¬IsFactor v z)
    (hp : ∀ p n, (p,n) ∈ periods → ∀ v : BinaryWord, IsFactor v z → v.length = n → ¬v.HasPeriod p) :
    ∀ k ≤ z.length, optBinaryOk targets periods (z.take k) = true := by
  intro k _
  have ha : (forbiddenBinary ++ targets).any (optMatchSuffix (z.take k)) = false := by
    by_contra h
    obtain ⟨v, hm, hc⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false h)
    have hv : IsFactor v z := by
      have he : optSuffix (z.take k) v.length = v := beq_iff_eq.mp hc
      exact he ▸ (optSuffix_factor (z.take k) v.length).trans (factor_take k z)
    rcases List.mem_append.mp hm with hb | ht'
    · exact hf v hb hv
    · exact ht v ht' hv
  have hb : periods.any (optBadPeriod (z.take k)) = false := by
    by_contra h
    obtain ⟨⟨p,n⟩, hm, hc⟩ := List.any_eq_true.mp (Bool.eq_true_of_ne_false h)
    obtain ⟨v, hv, hl, hp'⟩ := optBadPeriod_sound hc
    exact hp p n hm v (hv.trans (factor_take k z)) hl hp'
  simp [optBinaryOk, ha, hb]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem opt_odd_empty : optFrontier optBinaryAlphabet (optBinaryOk optOddTargets []) 13 = [] := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem opt_even_empty :
    optFrontier optBinaryAlphabet (optBinaryOk optEvenTargets [(3,7),(6,14)]) 16 = [] := by
  decide

/-- Three square factors suffice for binary descent words of length at least 13. -/
theorem odd_binary_square {z : BinaryWord} (hlen : 13 ≤ z.length) (hf : AvoidsForbidden z) :
    IsFactor [false,true,false,true] z ∨ IsFactor [true,false,true,false] z ∨
      IsFactor [true,false,false,true,true,false,false,true] z := by
  by_contra h
  have ht (v : BinaryWord) (hv : v ∈ optOddTargets) (hf' : IsFactor v z) : False := by
    simp only [optOddTargets, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h (Or.inl hf')
    · exact h (Or.inr (Or.inl hf'))
    · exact h (Or.inr (Or.inr hf'))
  have ho := optBinaryOk_of_bad (periods := []) hf ht (by simp)
  have he := mem_optFrontier mem_optBinaryAlphabet ho 13 hlen
  rw [opt_odd_empty] at he
  exact List.not_mem_nil he

/-- With the two additional period exclusions, the even-depth binary certificate closes at 16. -/
theorem even_binary_square {z : BinaryWord} (hlen : 16 ≤ z.length) (hf : AvoidsForbidden z)
    (h7 : ∀ v : BinaryWord, IsFactor v z → v.length = 7 → ¬v.HasPeriod 3)
    (h14 : ∀ v : BinaryWord, IsFactor v z → v.length = 14 → ¬v.HasPeriod 6) :
    IsFactor [true,false,true,false] z ∨ IsFactor [true,false,false,true,true,false,false,true] z ∨
      IsFactor [false,true,true,false,false,true,true,false] z := by
  by_contra h
  have ht (v : BinaryWord) (hv : v ∈ optEvenTargets) (hf' : IsFactor v z) : False := by
    simp only [optEvenTargets, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h (Or.inl hf')
    · exact h (Or.inr (Or.inl hf'))
    · exact h (Or.inr (Or.inr hf'))
  have hp : ∀ p n, (p,n) ∈ ([(3,7),(6,14)] : List (ℕ × ℕ)) →
      ∀ v : BinaryWord, IsFactor v z → v.length = n → ¬v.HasPeriod p := by
    intro p n hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h7
    · exact h14
  have ho := optBinaryOk_of_bad hf ht hp
  have he := mem_optFrontier mem_optBinaryAlphabet ho 16 hlen
  rw [opt_even_empty] at he
  exact List.not_mem_nil he


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem opt_even_frontier15 :
    optFrontier optBinaryAlphabet (optBinaryOk optEvenTargets [(3,7),(6,14)]) 15 =
      [[false,false,true,true,false,false,true,false,true,true,false,false,true,false,false],
       [true,true,false,true,true,false,false,true,false,true,true,false,false,true,true]] := by
  decide

/-- At length 15, the even-depth exclusions leave only two square-free exceptions
for the three square factors being sought. -/
theorem even_binary_square_or_exception {z : BinaryWord} (hlen : z.length = 15)
    (hf : AvoidsForbidden z)
    (h7 : ∀ v : BinaryWord, IsFactor v z → v.length = 7 → ¬v.HasPeriod 3)
    (h14 : ∀ v : BinaryWord, IsFactor v z → v.length = 14 → ¬v.HasPeriod 6) :
    (IsFactor [true,false,true,false] z ∨
      IsFactor [true,false,false,true,true,false,false,true] z ∨
      IsFactor [false,true,true,false,false,true,true,false] z) ∨
      z = [false,false,true,true,false,false,true,false,true,true,false,false,true,false,false] ∨
      z = [true,true,false,true,true,false,false,true,false,true,true,false,false,true,true] := by
  by_cases h : IsFactor [true,false,true,false] z ∨
      IsFactor [true,false,false,true,true,false,false,true] z ∨
      IsFactor [false,true,true,false,false,true,true,false] z
  · exact Or.inl h
  right
  have ht (v : BinaryWord) (hv : v ∈ optEvenTargets) (hf' : IsFactor v z) : False := by
    simp only [optEvenTargets, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact h (Or.inl hf')
    · exact h (Or.inr (Or.inl hf'))
    · exact h (Or.inr (Or.inr hf'))
  have hp : ∀ p n, (p,n) ∈ ([(3,7),(6,14)] : List (ℕ × ℕ)) →
      ∀ v : BinaryWord, IsFactor v z → v.length = n → ¬v.HasPeriod p := by
    intro p n hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h7
    · exact h14
  have ho := optBinaryOk_of_bad hf ht hp
  have he := mem_optFrontier mem_optBinaryAlphabet ho 15 (by omega)
  rw [opt_even_frontier15] at he
  have htake : z.take 15 = z := by rw [← hlen, List.take_length]
  rw [htake] at he
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using he

end TernarySixPalindromes
