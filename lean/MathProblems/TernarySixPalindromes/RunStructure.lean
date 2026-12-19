import MathProblems.TernarySixPalindromes.Encoding
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Tactic.FinCases

namespace TernarySixPalindromes

/-- The cyclic transition relation, excluding stays within a run. -/
def CycleStep (a b : Letter) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

def CyclePair (a b : Letter) : Prop :=
  CycleStep a b ∨ (a = b ∧ a ≠ 2)

def CyclicRuns : Word → Prop
  | a :: b :: w => CyclePair a b ∧ CyclicRuns (b :: w)
  | _ => True

private theorem cycle_next_unique (a b c : Letter) :
    CycleStep a b → c ≠ a → c ≠ b → CycleStep b c := by
  exact ((by unfold CycleStep; decide) : ∀ a b c : Letter, CycleStep a b → c ≠ a → c ≠ b → CycleStep b c) a b c

/-- Local restrictions forced by the six-member palindrome catalogue. -/
structure ShortRules (w : Word) : Prop where
  noDoubleTwo : ¬ IsFactor [2, 2] w
  noThree : ∀ a b, ¬ IsFactor [a, b, a] w
  noFour : ∀ a b, ¬ IsFactor [a, b, b, a] w

private theorem fit_prefix {α : Type} (xs ys : List α) : IsFactor xs (xs ++ ys) :=
  ⟨[], ys, by simp⟩

private theorem fit_tail {α : Type} (a : α) (xs : List α) : IsFactor xs (a :: xs) :=
  ⟨[a], [], by simp⟩

private theorem ShortRules.tail {w : Word} {a : Letter}
    (h : ShortRules (a :: w)) : ShortRules w :=
  ⟨fun H => h.noDoubleTwo (H.trans (fit_tail a w)),
    fun b c H => h.noThree b c (H.trans (fit_tail a w)),
    fun b c H => h.noFour b c (H.trans (fit_tail a w))⟩

private theorem short_stay {a : Letter} {w : Word} (h : ShortRules (a :: a :: w)) :
    a ≠ 2 := by
  intro E; subst a
  exact h.noDoubleTwo (fit_prefix [2, 2] w)

/-- Once the adjacent distinct letters agree with the order, all later runs do. -/
theorem cyclic_from_step (a b : Letter) (w : Word) (h : ShortRules (a :: b :: w))
    (ab : CycleStep a b) : CyclicRuns (a :: b :: w) := by
  refine ⟨Or.inl ab, ?_⟩
  cases w with
  | nil => trivial
  | cons c t =>
    have hca : c ≠ a := by
      intro E; subst c
      exact h.noThree a b (fit_prefix [a, b, a] t)
    by_cases hcb : c = b
    · subst c
      refine ⟨Or.inr ⟨rfl, short_stay h.tail⟩, ?_⟩
      cases t with
      | nil => trivial
      | cons d v =>
        have hda : d ≠ a := by
          intro E; subst d
          exact h.noFour a b (fit_prefix [a, b, b, a] v)
        have hdb : d ≠ b := by
          intro E; subst d
          exact h.tail.noThree b b (fit_prefix [b, b, b] v)
        exact cyclic_from_step b d v h.tail.tail (cycle_next_unique a b d ab hda hdb)
    · exact cyclic_from_step b c t h.tail (cycle_next_unique a b c ab hca hcb)
termination_by w.length

private theorem pair_from_two {b : Letter} (h : CyclePair 2 b) : b = 0 := by
  exact ((by unfold CyclePair CycleStep; decide) : ∀ b : Letter, CyclePair 2 b → b = 0) b h

private theorem pair_into_two {a : Letter} (h : CyclePair a 2) : a = 1 := by
  exact ((by unfold CyclePair CycleStep; decide) : ∀ a : Letter, CyclePair a 2 → a = 1) a h


private def asBit (a : Letter) : Bool := decide (a = 1)

private theorem digit_asBit (a : Letter) (h : a ≠ 2) : digit (asBit a) = a := by
  exact (by decide : ∀ a : Letter, a ≠ 2 → digit (asBit a) = a) a h

/-- The only possible missing half-boundary at an endpoint. -/
def EndpointCut (w : Word) : Prop := w = [] ∨ w = [2]

theorem EndpointCut.length_le_one {w : Word} (hw : EndpointCut w) : w.length ≤ 1 := by
  rcases hw with rfl | rfl <;> decide

/-- Decode from a first letter other than 2, allowing the final half boundary to be cut. -/
private theorem decode_from (a : Letter) (w : Word) (h : CyclicRuns (a :: w)) (ha : a ≠ 2) :
    ∃ v q, a :: w = encode v ++ q ∧ v.head? = some (asBit a) ∧ EndpointCut q := by
  cases w with
  | nil =>
    refine ⟨[asBit a], [], ?_, rfl, Or.inl rfl⟩
    simp [digit_asBit a ha]
  | cons b t =>
    have hab : CyclePair a b := h.1
    have hbt : CyclicRuns (b :: t) := h.2
    by_cases hb : b = 2
    · subst b
      have ha1 := pair_into_two hab
      subst a
      cases t with
      | nil => exact ⟨[true], [2], rfl, rfl, Or.inr rfl⟩
      | cons c r =>
        have hc := pair_from_two hbt.1
        subst c
        obtain ⟨v, q, hx, hv, hq⟩ := decode_from 0 r hbt.2 (by decide)
        refine ⟨true :: v, q, ?_, rfl, hq⟩
        change v.head? = some false at hv
        rw [encode_cons]
        simp [boundary, hv, digit, ← hx]
    · obtain ⟨v, q, hx, hv, hq⟩ := decode_from b t hbt hb
      refine ⟨asBit a :: v, q, ?_, rfl, hq⟩
      have seam : boundary [asBit a] v = [] := by
        have hs := ((by unfold CyclePair CycleStep; decide) : ∀ a b : Letter, CyclePair a b → a ≠ 2 → b ≠ 2 →
          ¬ (asBit a = true ∧ asBit b = false)) a b hab ha hb
        simp [boundary, hv, hs]
      rw [encode_cons]
      simp [seam, digit_asBit a ha, ← hx]
termination_by w.length

/-- A cyclic run word differs from the insertion encoding only by endpoint letters. -/
theorem decode_cyclic (w : Word) (h : CyclicRuns w) :
    ∃ v : BinaryWord, ∃ p q : Word, w = p ++ encode v ++ q ∧ EndpointCut p ∧ EndpointCut q := by
  cases w with
  | nil => exact ⟨[], [], [], rfl, Or.inl rfl, Or.inl rfl⟩
  | cons a w =>
    by_cases ha : a = 2
    · subst a
      cases w with
      | nil => exact ⟨[], [2], [], rfl, Or.inr rfl, Or.inl rfl⟩
      | cons b t =>
        have hb := pair_from_two h.1
        subst b
        obtain ⟨v, q, hx, _, hq⟩ := decode_from 0 t h.2 (by decide)
        exact ⟨v, [2], q, congrArg (List.cons 2) hx,
          Or.inr rfl, hq⟩
    · obtain ⟨v, q, hx, _, hq⟩ := decode_from a w h ha
      exact ⟨v, [], q, hx, Or.inl rfl, hq⟩

/-- Six concrete palindrome types; a full catalogue when the two doubles are distinct. -/
def sixCatalogue (a b : Letter) : Finset Word :=
  {[], [0], [1], [2], [a, a], [b, b]}

theorem exact_catalogue {w : Word} (h : AtMostSixPalindromes w)
    (hall : ∀ a : Letter, a ∈ w) {a b : Letter} (hab : a ≠ b)
    (ha : IsFactor [a, a] w) (hb : IsFactor [b, b] w) :
    PalindromicFactors w = ↑(sixCatalogue a b) := by
  have single (x : Letter) : [x] ∈ PalindromicFactors w :=
    ⟨(List.singleton_infix_iff x w).mpr (hall x), rfl⟩
  have hsub : (↑(sixCatalogue a b) : Set Word) ⊆ PalindromicFactors w := by
    intro v hv
    change v ∈ sixCatalogue a b at hv
    simp only [sixCatalogue, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h' | h' | h' | h' | h' | h' <;> subst v
    · exact nil_mem_palindromicFactors w
    · exact single 0
    · exact single 1
    · exact single 2
    · exact ⟨ha, rfl⟩
    · exact ⟨hb, rfl⟩
  have hcard : (sixCatalogue a b).card = 6 := by
    fin_cases a <;> fin_cases b <;> first | contradiction | decide
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_coe_finset, hcard]; exact h.2) h.1).symm

private theorem exists_third {a b : Letter} (hab : a ≠ b) :
    ∃ c : Letter, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;>
    first
    | contradiction
    | (refine ⟨0, ?_, ?_⟩ <;> decide)
    | (refine ⟨1, ?_, ?_⟩ <;> decide)
    | (refine ⟨2, ?_, ?_⟩ <;> decide)

private def labelMap (x y z : Letter) (i : Letter) : Letter :=
  if i = 0 then x else if i = 1 then y else z

private theorem labelMap_inj {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (labelMap x y z) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [labelMap, eq_comm]

private noncomputable def labeling {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Letter ≃ Letter :=
  Equiv.ofBijective (labelMap x y z)
    ⟨labelMap_inj hxy hxz hyz, Finite.surjective_of_injective (labelMap_inj hxy hxz hyz)⟩

@[simp] private theorem labeling_zero {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : labeling hxy hxz hyz 0 = x := rfl

@[simp] private theorem labeling_one {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : labeling hxy hxz hyz 1 = y := rfl

@[simp] private theorem labeling_two {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : labeling hxy hxz hyz 2 = z := rfl

@[simp] private theorem labeling_symm_zero {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (labeling hxy hxz hyz).symm x = 0 := by
  apply (labeling hxy hxz hyz).injective
  simp

@[simp] private theorem labeling_symm_one {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (labeling hxy hxz hyz).symm y = 1 := by
  apply (labeling hxy hxz hyz).injective
  simp

@[simp] private theorem labeling_symm_two {x y z : Letter} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : (labeling hxy hxz hyz).symm z = 2 := by
  apply (labeling hxy hxz hyz).injective
  simp

/-- Choose a labeling compatible with the first nonconstant transition and the undoubled letter. -/
private theorem orientPair (a b c : Letter) (hab : a ≠ b) :
    ∃ e : Letter ≃ Letter, e 2 = c ∧ CycleStep (e.symm a) (e.symm b) := by
  by_cases ha : a = c
  · subst c
    obtain ⟨d, hdb, hda⟩ := exists_third hab.symm
    exact ⟨labeling hdb.symm hab.symm hda, rfl, by simp [CycleStep]⟩
  by_cases hb : b = c
  · subst c
    obtain ⟨d, hda, hdb⟩ := exists_third hab
    exact ⟨labeling hda hdb hab, rfl, by simp [CycleStep]⟩
  · exact ⟨labeling hab ha hb, rfl, by simp [CycleStep]⟩

private theorem normalize_rules {w : Word} {a b c : Letter}
    (hc' : c ≠ a ∧ c ≠ b) (cat : PalindromicFactors w = ↑(sixCatalogue a b))
    (e : Letter ≃ Letter) (he : e 2 = c) : ShortRules (w.map e.symm) := by
  have transfer {v : Word} (hv : IsFactor v (w.map e.symm)) :
      IsFactor (v.map e) w := by
    simpa [List.map_map, Function.comp_def] using hv.map e
  have onlyShort {v : Word} (hv : v ∈ PalindromicFactors w) : v.length ≤ 2 := by
    rw [cat] at hv
    have hh : v ∈ sixCatalogue a b := hv
    simp only [sixCatalogue, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with h' | h' | h' | h' | h' | h' <;> subst v <;> simp
  constructor
  · intro H
    have H' : IsFactor [c,c] w := by simpa [he] using transfer H
    have hp : [c,c] ∈ PalindromicFactors w := ⟨H', rfl⟩
    rw [cat] at hp
    have hp' : [c,c] ∈ sixCatalogue a b := hp
    simp [sixCatalogue, hc'.1, hc'.2] at hp'
  · intro x y H
    have h' := onlyShort ⟨transfer H, rfl⟩
    simp at h'
  · intro x y H
    have h' := onlyShort ⟨transfer H, rfl⟩
    simp at h'

/-- Normalize the alphabet so that stays are 00 or 11, and all changes are 01, 12 or 20. -/
theorem cyclic_normalization {w : Word} (hlen : 3 ≤ w.length)
    (hf : NineFourthFree w) (hp : AtMostSixPalindromes w)
    (structureData : (∀ a : Letter, a ∈ w) ∧
      ∃ a b : Letter, a ≠ b ∧ IsFactor [a, a] w ∧ IsFactor [b, b] w) :
    ∃ e : Letter ≃ Letter, CyclicRuns (w.map e.symm) := by
  obtain ⟨hall, a, b, hab, ha, hb⟩ := structureData
  obtain ⟨c, hca, hcb⟩ := exists_third hab
  have cat := exact_catalogue hp hall hab ha hb
  have rules := fun e he => normalize_rules ⟨hca, hcb⟩ cat e he
  obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, v⟩⟩⟩ := w
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · by_cases hxy : x = y
    · subst y
      have hxz : x ≠ z := by
        intro h; subst z
        have hper : ([x,x,x] : Word).HasPeriod 1 := by
          rw [List.hasPeriod_iff_getElem?]
          intro i hi
          have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hi' with rfl | rfl <;> rfl
        have H := hf [x,x,x] (fit_prefix _ v) 1 (by decide) hper
        simp at H
      obtain ⟨e, he, hstep⟩ := orientPair x z c hxz
      refine ⟨e, ?_⟩
      have h := rules e he
      change ShortRules (e.symm x :: e.symm x :: e.symm z :: v.map e.symm) at h
      exact ⟨Or.inr ⟨rfl, short_stay h⟩,
        cyclic_from_step (e.symm x) (e.symm z) _ h.tail hstep⟩
    · obtain ⟨e, he, hstep⟩ := orientPair x y c hxy
      exact ⟨e, cyclic_from_step (e.symm x) (e.symm y) _ (rules e he) hstep⟩

/-- After relabeling, trim at most one letter from each endpoint and decode. -/
theorem exists_encoded_factor_of_structure (w : Word) (hlen : 3 ≤ w.length)
    (hf : NineFourthFree w) (hp : AtMostSixPalindromes w)
    (structureData : (∀ a : Letter, a ∈ w) ∧
      ∃ a b : Letter, a ≠ b ∧ IsFactor [a, a] w ∧ IsFactor [b, b] w) :
    ∃ e : Letter ≃ Letter, ∃ v : BinaryWord,
      IsFactor ((encode v).map e) w ∧ w.length ≤ (encode v).length + 2 := by
  obtain ⟨e, he⟩ := cyclic_normalization hlen hf hp structureData
  obtain ⟨v, p, q, h, hp', hq'⟩ := decode_cyclic (w.map e.symm) he
  have hfactor : IsFactor (encode v) (w.map e.symm) := factor_iff_exists.mpr ⟨p, q, h⟩
  have hf' : IsFactor ((encode v).map e) w := by
    simpa [List.map_map, Function.comp_def] using hfactor.map e
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_map] at hl
  exact ⟨e, v, hf', by
    have := hp'.length_le_one
    have := hq'.length_le_one
    omega⟩

end TernarySixPalindromes
