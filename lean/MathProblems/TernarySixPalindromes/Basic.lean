import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Sublists

namespace TernarySixPalindromes

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev BinaryWord := List Bool

/-- A contiguous factor, not a possibly scattered sublist. -/
abbrev IsFactor {α : Type*} (v w : List α) : Prop := v <:+: w

def IsPalindrome {α : Type*} (v : List α) : Prop := v.reverse = v

/-- A set of palindrome types, including the empty word. -/
def PalindromicFactors {α : Type*} (w : List α) : Set (List α) :=
  {v | IsFactor v w ∧ IsPalindrome v}

def AtMostSixPalindromes (w : Word) : Prop :=
  (PalindromicFactors w).Finite ∧ (PalindromicFactors w).ncard ≤ 6

/-- The nonstrict exponent cutoff is forbidden, including equality. -/
def NineFourthFree (w : Word) : Prop :=
  ∀ v, IsFactor v w → ∀ p : ℕ, 0 < p → v.HasPeriod p → 4 * v.length < 9 * p

def HasSquareRoot {α : Type*} (w u : List α) : Prop :=
  u ≠ [] ∧ IsFactor (u ++ u) w

def rootLength (s : ℕ) : ℕ :=
  if s % 2 = 0 then (4 * 2 ^ s - 1) / 3 else (4 * 2 ^ s + 1) / 3

theorem factor_iff_exists {α : Type*} {v w : List α} :
    IsFactor v w ↔ ∃ p q : List α, w = p ++ v ++ q := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨p, q, h.symm⟩
  · rintro ⟨p, q, h⟩
    exact ⟨p, q, h.symm⟩

theorem factor_take {α : Type*} (n : ℕ) (w : List α) :
    IsFactor (w.take n) w := (List.take_prefix n w).isInfix

theorem factor_drop {α : Type*} (n : ℕ) (w : List α) :
    IsFactor (w.drop n) w :=
  (List.drop_suffix n w).isInfix

theorem factor_slice {α : Type*} (i n : ℕ) (w : List α) :
    IsFactor ((w.drop i).take n) w := (factor_take n _).trans (factor_drop i _)

theorem factor_flatMap {α β : Type*} (f : α → List β) {v w : List α}
    (h : IsFactor v w) : IsFactor (v.flatMap f) (w.flatMap f) := by
  obtain ⟨p, q, rfl⟩ := factor_iff_exists.mp h
  exact ⟨p.flatMap f, q.flatMap f, by simp⟩

@[simp] theorem mem_palindromicFactors {α : Type*} {v w : List α} :
    v ∈ PalindromicFactors w ↔ IsFactor v w ∧ IsPalindrome v := Iff.rfl

theorem nil_mem_palindromicFactors {α : Type*} (w : List α) :
    [] ∈ PalindromicFactors w := ⟨List.nil_infix, rfl⟩

theorem palindromicFactors_mono {α : Type*} {v w : List α} (hv : IsFactor v w) :
    PalindromicFactors v ⊆ PalindromicFactors w :=
  fun _ ⟨h, hpal⟩ => ⟨h.trans hv, hpal⟩

theorem AtMostSixPalindromes.factor {v w : Word} (hw : AtMostSixPalindromes w)
    (hv : IsFactor v w) : AtMostSixPalindromes v :=
  ⟨hw.1.subset (palindromicFactors_mono hv),
    (Set.ncard_le_ncard (palindromicFactors_mono hv) hw.1).trans hw.2⟩

theorem NineFourthFree.factor {v w : Word} (hw : NineFourthFree w)
    (hv : IsFactor v w) : NineFourthFree v :=
  fun u hu p hp hper => hw u (hu.trans hv) p hp hper

theorem HasSquareRoot.factor {α : Type*} {u v w : List α}
    (hu : HasSquareRoot v u) (hv : IsFactor v w) : HasSquareRoot w u :=
  ⟨hu.1, hu.2.trans hv⟩

theorem palindromicFactors_finite {α : Type*} (w : List α) :
    (PalindromicFactors w).Finite := by
  exact w.sublists.finite_toSet.subset
    (fun _ hv => List.mem_sublists.mpr hv.1.sublist)

theorem isPalindrome_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (v : List α) : IsPalindrome (v.map f) ↔ IsPalindrome v := by
  unfold IsPalindrome
  rw [← List.map_reverse]
  exact List.map_inj_right (fun _ _ h => hf h)

theorem map_hasPeriod {α β : Type*} (f : α → β) {v : List α} {p : ℕ}
    (hp : v.HasPeriod p) : (v.map f).HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?] at hp ⊢
  intro i hi
  simpa only [List.getElem?_map] using
    congrArg (Option.map f) (hp i (by simpa only [List.length_map] using hi))

theorem hasPeriod_map_iff {α β : Type*} (e : α ≃ β) {v : List α} {p : ℕ} :
    (v.map e).HasPeriod p ↔ v.HasPeriod p := by
  constructor
  · intro h
    have h' := map_hasPeriod (⇑e.symm) h
    simpa [List.map_map, Function.comp_def] using h'
  · exact map_hasPeriod e

theorem palindromicFactors_map {α β : Type*} (e : α ≃ β) (w : List α) :
    PalindromicFactors (w.map e) = (List.map e) '' PalindromicFactors w := by
  ext v
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := List.infix_map_iff.mp h.1
    exact ⟨u, ⟨hu, (isPalindrome_map_iff e.injective _).mp h.2⟩, rfl⟩
  · rintro ⟨u, ⟨hu, hup⟩, rfl⟩
    exact ⟨hu.map e, (isPalindrome_map_iff e.injective _).mpr hup⟩

theorem AtMostSixPalindromes.map {w : Word} (hw : AtMostSixPalindromes w)
    (e : Letter ≃ Letter) : AtMostSixPalindromes (w.map e) := by
  unfold AtMostSixPalindromes at hw ⊢
  rw [palindromicFactors_map]
  refine ⟨hw.1.image _, ?_⟩
  rw [Set.ncard_image_of_injective _ (fun _ _ h => (List.map_inj_right
    (f := e) (fun _ _ heq => e.injective heq)).mp h)]
  exact hw.2

theorem NineFourthFree.map {w : Word} (hw : NineFourthFree w)
    (e : Letter ≃ Letter) : NineFourthFree (w.map e) := by
  intro v hv p hp hper
  obtain ⟨u, hu, rfl⟩ := List.infix_map_iff.mp hv
  simpa only [List.length_map] using hw u hu p hp ((hasPeriod_map_iff e).mp hper)

theorem AtMostSixPalindromes.iff_ncard_le {w : Word} :
    AtMostSixPalindromes w ↔ (PalindromicFactors w).ncard ≤ 6 :=
  ⟨And.right, fun h => ⟨palindromicFactors_finite w, h⟩⟩

theorem factor_hasPeriod {α : Type*} {v w : List α} {p : ℕ}
    (h : IsFactor v w) (hp : w.HasPeriod p) : v.HasPeriod p := by
  obtain ⟨l, r, rfl⟩ := factor_iff_exists.mp h
  exact hp.factor

theorem NineFourthFree.not_factor_of_period {w v : Word} (hw : NineFourthFree w)
    {p : ℕ} (hp : 0 < p) (hper : v.HasPeriod p) (hlen : 9 * p ≤ 4 * v.length) :
    ¬ IsFactor v w := fun hv => (Nat.not_lt_of_ge hlen) (hw v hv p hp hper)

theorem nineFourthFree_map_iff (e : Letter ≃ Letter) (w : Word) :
    NineFourthFree (w.map e) ↔ NineFourthFree w := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def] using h.map e.symm
  · exact fun h => h.map e

theorem atMostSixPalindromes_map_iff (e : Letter ≃ Letter) (w : Word) :
    AtMostSixPalindromes (w.map e) ↔ AtMostSixPalindromes w := by
  constructor
  · intro h
    simpa [List.map_map, Function.comp_def] using h.map e.symm
  · exact fun h => h.map e

end TernarySixPalindromes
