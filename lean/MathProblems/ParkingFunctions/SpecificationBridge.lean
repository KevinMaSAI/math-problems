import MathProblems.ParkingFunctions.Cardinality
import Mathlib.Data.List.OfFn

/-! Independent semantic definitions for counting the genuine finite preference classes. -/

namespace ParkingFunctions.Reference

abbrev Preference (n : ℕ) := Fin n → Fin n

def values {n : ℕ} (f : Preference n) : List ℕ :=
  List.ofFn (fun i => (f i).val + 1)

/-- The usual nondecreasing rearrangement condition. -/
def SortedParking {n : ℕ} (f : Preference n) : Prop :=
  ∃ b : List ℕ, (values f).Perm b ∧ b.Pairwise (· ≤ ·) ∧
    ∀ i (hi : i < b.length), b[i] ≤ i+1

def adjacentSign (x y : ℕ) : Sign :=
  if x = y then .T else if x < y then .A else .D

/-- Zip the preferences with the one-place shifted list. -/
def adjacentWord {n : ℕ} (f : Preference n) : List Sign :=
  List.zipWith adjacentSign (values f) (values f).tail

noncomputable def refClass (n : ℕ) (w : List Sign) : Finset (Preference n) := by
  classical
  exact Finset.univ.filter (fun f => SortedParking f ∧ adjacentWord f = w)

noncomputable def size (n : ℕ) (w : List Sign) : ℕ :=
  (refClass n w).card

def Maximizes (n : ℕ) (w : List Sign) : Prop :=
  ∀ u : List Sign, u.length = n-1 → size n u ≤ size n w

theorem values_injective (n : ℕ) : Function.Injective (@values n) := by
  intro a b hab
  have hf := List.ofFn_injective hab
  funext i
  have he := congrFun hf i
  change (a i).val + 1 = (b i).val + 1 at he
  exact Fin.ext (by omega)

@[simp] theorem sortedParking_iff (f : Preference n) :
    SortedParking f ↔ IsParking (values f) := by
  rw [parking_iff_sorted_rearrangement]
  constructor
  · rintro ⟨b, hperm, hsort, hb⟩
    refine ⟨b, hperm, hsort, ?_, hb⟩
    intro x hx
    have hx' := hperm.mem_iff.mpr hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx'
    omega
  · rintro ⟨b, hp, hs, _, hb⟩
    exact ⟨b, hp, hs, hb⟩

theorem adjacentSign_eq (x y : ℕ) : adjacentSign x y = compareSign x y := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · simp [adjacentSign, Nat.ne_of_lt h, h, compareSign_eq_A.mpr h]
  · simp [adjacentSign, compareSign_eq_T.mpr rfl]
  · have h' : ¬ x < y := by omega
    simp [adjacentSign, Ne.symm (Nat.ne_of_lt h), h', compareSign_eq_D.mpr h]

private theorem zipped_eq_encode (a : List ℕ) :
    List.zipWith adjacentSign a a.tail = encode a := by
  induction a with
  | nil => rfl
  | cons x tail ih =>
    cases tail with
    | nil => rfl
    | cons y ys =>
      change adjacentSign x y :: List.zipWith adjacentSign (y::ys) ys =
        compareSign x y :: encode (y::ys)
      rw [adjacentSign_eq, ← ih]
      rfl

@[simp] theorem adjacentWord_eq (f : Preference n) :
    adjacentWord f = encode (values f) := zipped_eq_encode _

theorem image_refClass (n : ℕ) (w : List Sign) :
    (refClass n w).image values = parkingClass n w := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hh : SortedParking f ∧ adjacentWord f = w := (Finset.mem_filter.mp hf).2
    exact mem_parkingClass.mpr ⟨List.length_ofFn, (sortedParking_iff _).mp hh.1,
      (adjacentWord_eq f) ▸ hh.2⟩
  · intro ha
    obtain ⟨hlen, hp, he⟩ := mem_parkingClass.mp ha
    have hw : a ∈ allWords n := mem_allWords.mpr ⟨hlen, fun x hx =>
      ⟨hp.1 x hx, hlen ▸ hp.le_length hx⟩⟩
    obtain ⟨f, hf, hfa⟩ := Finset.mem_image.mp hw
    have hfa' : values f = a := hfa
    refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, ?_⟩, hfa'⟩
    exact ⟨(sortedParking_iff _).mpr (hfa'.symm ▸ hp), by simpa [hfa'] using he⟩

theorem size_eq_classSize (n : ℕ) (w : List Sign) : size n w = classSize n w := by
  unfold size classSize
  rw [← image_refClass, Finset.card_image_of_injective _ (values_injective n)]

theorem maximizes_iff (n : ℕ) (w : List Sign) :
    Maximizes n w ↔ IsMaximizer n w := by
  simp only [Maximizes, IsMaximizer, size_eq_classSize]

end ParkingFunctions.Reference
