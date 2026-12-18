import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.WordOps

namespace ParkingFunctions

/-- For an even number of preferences, reversing a word switches alternating direction. -/
theorem reverse_alternating_even {n : ℕ} {a : List ℕ} {d : Sign}
    (hn : a.length = n) (he : Even n) (ha : encode a = alt d (n-1)) :
    encode a.reverse = alt d.flip (n-1) := by
  rw [encode_reverse, ha]
  by_cases hz : n = 0
  · simp [hz]
  have hm : Odd (n-1) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at he
    omega
  rw [alt_reverse_odd _ hm, alt_flip]

/-- Reversal is a bijection between the two alternating parking classes at even length. -/
theorem classSize_alt_even (n : ℕ) (he : Even n) :
    classSize n (alt .A (n-1)) = classSize n (alt .D (n-1)) := by
  have hdir (d : Sign) : classSize n (alt d (n-1)) ≤ classSize n (alt d.flip (n-1)) := by
    apply classSize_le_of_injection List.reverse
    · intro a ha
      obtain ⟨hl, hp, henc⟩ := mem_parkingClass.mp ha
      exact mem_parkingClass.mpr ⟨by simpa using hl, hp.perm (List.reverse_perm a).symm,
        reverse_alternating_even hl he henc⟩
    · intro a _ b _ hab
      exact List.reverse_injective hab
  exact Nat.le_antisymm (hdir .A) (hdir .D)

end ParkingFunctions
