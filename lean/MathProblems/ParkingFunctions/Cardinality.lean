import MathProblems.ParkingFunctions.Closure
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

namespace ParkingFunctions

/-- Each zero-based choice of a value is translated to one-based preferences. -/
def allWords (n : ℕ) : Finset (List ℕ) :=
  Finset.univ.image (fun f : Fin n → Fin n =>
    List.ofFn (fun i => (f i).val + 1))

theorem mem_allWords {a : List ℕ} {n : ℕ} :
    a ∈ allWords n ↔ a.length = n ∧ ∀ x ∈ a, 0 < x ∧ x ≤ n := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    refine ⟨List.length_ofFn, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have := (f i).isLt
    omega
  · rintro ⟨ha, hvals⟩
    let f (i : Fin n) : Fin n := by
      have hi : i.val < a.length := by omega
      have hv := hvals a[i.val] (List.getElem_mem hi)
      exact ⟨a[i.val]-1, by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨f, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [ha])
    intro i hi hi'
    have hv := hvals a[i] (List.getElem_mem hi')
    rw [List.getElem_ofFn]
    change a[i]-1+1 = a[i]
    omega

def parkingCheck (a : List ℕ) : Bool :=
  a.all (fun x => decide (0 < x)) &&
    (List.range (a.length+1)).all (fun t => decide (t ≤ (a.filter (· ≤ t)).length))

@[simp] theorem parkingCheck_correct (a : List ℕ) :
    parkingCheck a = true ↔ IsParking a := by
  simp only [parkingCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, IsParking]
  constructor
  · intro h
    exact ⟨h.1, fun t ht => h.2 t (by omega)⟩
  · intro h
    exact ⟨h.1, fun t ht => h.2 t (by omega)⟩

def parkingClass (n : ℕ) (w : List Sign) : Finset (List ℕ) :=
  (allWords n).filter (fun a => parkingCheck a = true ∧ encode a = w)

def classSize (n : ℕ) (w : List Sign) : ℕ :=
  (parkingClass n w).card

def IsMaximizer (n : ℕ) (w : List Sign) : Prop :=
  ∀ v : List Sign, v.length = n-1 → classSize n v ≤ classSize n w

@[simp] theorem mem_parkingClass {a : List ℕ} {n : ℕ} {w : List Sign} :
    a ∈ parkingClass n w ↔ a.length = n ∧ IsParking a ∧ encode a = w := by
  simp only [parkingClass, Finset.mem_filter, mem_allWords, parkingCheck_correct]
  constructor
  · rintro ⟨⟨h, -⟩, hp, hw⟩
    exact ⟨h, hp, hw⟩
  · rintro ⟨h, hp, hw⟩
    exact ⟨⟨h, fun x hx => ⟨hp.1 x hx, h ▸ hp.le_length hx⟩⟩, hp, hw⟩

theorem classSize_le_of_injection {n : ℕ} {u v : List Sign}
    (f : List ℕ → List ℕ)
    (hf : ∀ a ∈ parkingClass n u, f a ∈ parkingClass n v)
    (hi : Set.InjOn f (parkingClass n u)) :
    classSize n u ≤ classSize n v := by
  have hs : (parkingClass n u).image f ⊆ parkingClass n v := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hf a ha
  unfold classSize
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_le_card hs

theorem classSize_lt_of_injection {n : ℕ} {u v : List Sign}
    (f : List ℕ → List ℕ)
    (hf : ∀ a ∈ parkingClass n u, f a ∈ parkingClass n v)
    (hi : Set.InjOn f (parkingClass n u)) (b : List ℕ) (hb : b ∈ parkingClass n v)
    (hmiss : ∀ a ∈ parkingClass n u, f a ≠ b) :
    classSize n u < classSize n v := by
  have hs : (parkingClass n u).image f ⊆ parkingClass n v := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hf a ha
  have hn : ¬ parkingClass n v ⊆ (parkingClass n u).image f := by
    intro h
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp (h hb)
    exact hmiss a ha hfa
  unfold classSize
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_lt_card (ssubset_of_subset_not_subset hs hn)

theorem class_two_ascent : classSize 2 [.A] = 1 := by decide +kernel
theorem class_two_descent : classSize 2 [.D] = 1 := by decide +kernel
theorem class_two_tie : classSize 2 [.T] = 1 := by decide +kernel
theorem class_one_empty : classSize 1 [] = 1 := by decide +kernel

end ParkingFunctions
