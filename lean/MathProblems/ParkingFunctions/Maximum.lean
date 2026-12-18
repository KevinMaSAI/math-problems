import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.WordOps

namespace ParkingFunctions

def comparisonWords : ℕ → List (List Sign)
  | 0 => [[]]
  | m+1 => ([.A, .D, .T] : List Sign).flatMap
    (fun d => (comparisonWords m).map (fun w => d :: w))

@[simp] theorem mem_comparisonWords (w : List Sign) (m : ℕ) :
    w ∈ comparisonWords m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [comparisonWords, List.length_eq_zero_iff]
  | succ m ih =>
    constructor
    · intro hw
      obtain ⟨d, _, hv⟩ := List.mem_flatMap.mp hw
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hv
      simp [(ih v).mp hv']
    · intro hw
      cases w with
      | nil => simp at hw
      | cons d v =>
        have hd : d ∈ ([.A, .D, .T] : List Sign) := by cases d <;> simp
        have hv : v.length = m := by
          have : v.length + 1 = m + 1 := hw
          omega
        exact List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨v, (ih v).mpr hv, rfl⟩⟩

def maximumClassSize (n : ℕ) : ℕ :=
  ((comparisonWords (n-1)).map (classSize n)).foldr max 0

private theorem le_foldr_max {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_max_left _ _
    · exact (ih hx').trans (Nat.le_max_right _ _)

private theorem foldr_max_le {xs : List ℕ} {x : ℕ} (h : ∀ y ∈ xs, y ≤ x) :
    xs.foldr max 0 ≤ x := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    exact max_le (h y (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem maximumClassSize_eq_of_maximizer {n : ℕ} {w : List Sign}
    (hw : w.length = n-1) (h : IsMaximizer n w) :
    maximumClassSize n = classSize n w := by
  apply Nat.le_antisymm
  · apply foldr_max_le
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact h u ((mem_comparisonWords u _).mp hu)
  · exact le_foldr_max (List.mem_map.mpr ⟨w, (mem_comparisonWords w _).mpr hw, rfl⟩)

end ParkingFunctions
