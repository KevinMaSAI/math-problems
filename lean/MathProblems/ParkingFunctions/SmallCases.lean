import MathProblems.ParkingFunctions.Cardinality

namespace ParkingFunctions

/-- All parking preferences of a given length, before imposing an encoding. -/
def parkingPreferences (n : ℕ) : Finset (List ℕ) :=
  (allWords n).filter (fun a => parkingCheck a = true)

@[simp] theorem mem_parkingPreferences {n : ℕ} {a : List ℕ} :
    a ∈ parkingPreferences n ↔ a.length = n ∧ IsParking a := by
  simp only [parkingPreferences, Finset.mem_filter, mem_allWords, parkingCheck_correct]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hlen, hp⟩
    exact ⟨⟨hlen, fun x hx => ⟨hp.1 x hx, hlen ▸ hp.le_length hx⟩⟩, hp⟩

theorem parkingPreferences_one : parkingPreferences 1 = {[1]} := by decide +kernel

theorem parkingPreferences_two :
    parkingPreferences 2 = {[1, 1], [1, 2], [2, 1]} := by decide +kernel

theorem sample_alt_three : classSize 3 (alt .A 2) = 4 := by decide +kernel
theorem sample_alt_four : classSize 4 (alt .A 3) = 17 := by decide +kernel

end ParkingFunctions
