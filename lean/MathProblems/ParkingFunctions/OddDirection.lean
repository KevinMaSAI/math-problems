import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.Rotation
import MathProblems.ParkingFunctions.Witness

namespace ParkingFunctions

/-- Apply the odd prefix rotation to the whole word. -/
def wholeRotation : List ℕ → List ℕ
  | [] => []
  | a :: l => rotation a l.dropLast (l.getLastD 0)

@[simp] private theorem wholeRotation_cons_snoc (a z : ℕ) (m : List ℕ) :
    wholeRotation (a :: (m ++ [z])) = rotation a m z := by
  simp [wholeRotation]

private theorem odd_class_data {n : ℕ} {l : List ℕ}
    (hn : 3 ≤ n) (ho : Odd n) (hl : l.length = n)
    (he : encode l = alt .D (n-1)) :
    ∃ a m z, l = a :: (m ++ [z]) ∧ m.length + 2 = n ∧ m ≠ [] ∧
      Even (m.length-1) ∧ encode (a :: (m ++ [z])) = alt .D (m.length+1) ∧
      m.headD 0 < a ∧ m.getLastD 0 < z := by
  obtain ⟨a,m,z,rfl,hm,hmEven⟩ := odd_prefix_split l (by omega) (by simpa [hl] using ho)
  have hml : m.length + 2 = n := by simpa using hl
  have he' : encode (a :: (m ++ [z])) = alt .D (m.length+1) := by
    rw [he, show n-1 = m.length+1 by omega]
  obtain ⟨hfirst, hlast⟩ := peak_ends a m z hm hmEven he'
  exact ⟨a,m,z,rfl,hml,hm,hmEven,he',hfirst,hlast⟩

theorem classSize_alt_odd_strict (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    classSize n (alt .D (n-1)) < classSize n (alt .A (n-1)) := by
  let b := altWitness .A n (some (n-2))
  have hb : b ∈ parkingClass n (alt .A (n-1)) :=
    mem_parkingClass.mpr ⟨length_altWitness _ _ _,
      parking_altWitness (by decide) hn _, encode_altWitness (by decide) hn _⟩
  refine classSize_lt_of_injection wholeRotation ?_ ?_ b hb ?_
  · intro l hl
    obtain ⟨hlen,hp,he⟩ := mem_parkingClass.mp hl
    obtain ⟨a,m,z,rfl,hml,hm,hmE,he',hfirst,hlast⟩ := odd_class_data hn ho hlen he
    apply mem_parkingClass.mpr
    rw [wholeRotation_cons_snoc]
    refine ⟨(length_rotation _ _ _).trans hml, ?_, ?_⟩
    · simpa using rotation_parking a m z [] hm hfirst (by simpa using hp)
    · rw [rotation_flips a m z hm hmE he', show m.length+1 = n-1 by omega]
  · have hinv : ∀ l ∈ parkingClass n (alt .D (n-1)), rotationInv (wholeRotation l) = l := by
      intro l hl
      obtain ⟨hlen,_,he⟩ := mem_parkingClass.mp hl
      obtain ⟨a,m,z,rfl,_,hm,_,_,hfirst,hlast⟩ := odd_class_data hn ho hlen he
      rw [wholeRotation_cons_snoc, rotation_inv a m z hm hfirst hlast]
    intro x hx y hy hxy
    exact (hinv x hx).symm.trans ((congrArg rotationInv hxy).trans (hinv y hy))
  · intro l hl heq
    obtain ⟨hlen,hp,he⟩ := mem_parkingClass.mp hl
    obtain ⟨a,m,z,rfl,_,hm,_,_,hfirst,hlast⟩ := odd_class_data hn ho hlen he
    rw [wholeRotation_cons_snoc] at heq
    have htake : b.take n = b := List.take_of_length_le (by simp [b])
    have hbend := take_altWitness_A_odd (n := n) hn (Nat.le_refl n) (Nat.odd_iff.mp ho)
    change (b.take n).headD 0 = 1 ∧ (b.take n).getLastD 0 = 1 ∧
      (b.take n).dropLast.getLastD 0 = n at hbend
    rw [htake] at hbend
    obtain ⟨hb0,hb1,hbn⟩ := hbend
    have hh : (rotation a m z).headD 0 = (rotation a m z).getLastD 0 := by
      rw [heq, hb0, hb1]
    obtain ⟨haz,hpa⟩ := rotation_ends_eq a m z hm hfirst hlast hh
    have ha : n = a := by rw [heq, hbn] at hpa; exact hpa
    have hcount := hp.not_two_max
    rw [hlen, ← haz, ← ha] at hcount
    simp [List.count_append] at hcount

end ParkingFunctions
