import MathProblems.ParkingFunctions.Rotation
import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.Witness

namespace ParkingFunctions

private def oddCore (d : Sign) (t : ℕ) (l : List ℕ) : List ℕ :=
  let a := l.headD 0
  let m := l.tail.dropLast
  let z := l.getLastD 0
  match d with
  | .D => rotation a m z
  | _ => thresholdRotation t a m z

private def oddCoreInv (d : Sign) (t : ℕ) (l : List ℕ) : List ℕ :=
  match d with
  | .D => rotationInv l
  | _ => thresholdRotationInv t l

private def oddRepair (d : Sign) (k : ℕ) (a : List ℕ) : List ℕ :=
  oddCore d ((a.drop k).headD 0) (a.take k) ++ a.drop k

private def oddRepairInv (d : Sign) (k : ℕ) (a : List ℕ) : List ℕ :=
  oddCoreInv d ((a.drop k).headD 0) (a.take k) ++ a.drop k

private theorem oddCore_cons_snoc (d : Sign) (t a : ℕ) (m : List ℕ) (z : ℕ) :
    oddCore d t (a :: (m ++ [z])) =
    match d with
    | .D => rotation a m z
    | _ => thresholdRotation t a m z := by
  have hz : (a :: (m ++ [z])).getLastD 0 = z := by
    rw [← List.cons_append, List.getLastD_concat]
  simp only [oddCore, List.headD_cons, List.tail_cons, List.dropLast_concat, hz]

private theorem oddRepair_append (d : Sign) (k : ℕ) (u v : List ℕ) (hu : u.length = k) :
    oddRepair d k (u++v) = oddCore d (v.headD 0) u ++ v := by
  unfold oddRepair
  rw [List.take_left' hu, List.drop_left' hu]

private theorem oddRepairInv_append (d : Sign) (k : ℕ) (u v : List ℕ) (hu : u.length = k) :
    oddRepairInv d k (u++v) = oddCoreInv d (v.headD 0) u ++ v := by
  unfold oddRepairInv
  rw [List.take_left' hu, List.drop_left' hu]

private theorem odd_data {a : List ℕ} {d : Sign} {r : List Sign} {k : ℕ}
    (henc : encode a = alt d (k-1) ++ d.flip :: r) (hk : 3 ≤ k) (ho : Odd k) :
    ∃ x m z t s, a = (x :: (m ++ [z])) ++ t :: s ∧
      m.length+2 = k ∧ m ≠ [] ∧ Even (m.length-1) ∧
      encode (x :: (m ++ [z])) = alt d (m.length+1) ∧
      compareSign z t = d.flip ∧ encode (t::s) = r := by
  obtain ⟨l,v,hl,hv,ha,henc,hbd,he⟩ := encode_split henc
  have hlen : l.length = k := by
    have e := congrArg List.length henc
    simp only [length_encode,length_alt] at e
    have hpos : 1 ≤ l.length := by
      cases l with
      | nil => exact (hl rfl).elim
      | cons _ _ => simp only [List.length_cons]; omega
    omega
  obtain ⟨x,m,z,rfl,hm,hme⟩ := odd_prefix_split l (by omega)
    (hlen.symm ▸ ho)
  cases v with
  | nil => contradiction
  | cons t s =>
    have hm' : m.length+2 = k := by simp at hlen; omega
    have hz : (x :: (m ++ [z])).getLastD 0 = z := by
      rw [← List.cons_append, List.getLastD_concat]
    exact ⟨x,m,z,t,s,ha,hm',hm,hme,by simpa [show k-1=m.length+1 by omega] using henc,
      by simpa only [hz,List.headD_cons] using hbd, he⟩

/-- Both odd branches preserve the full class encoding and have an explicit inverse. -/
private theorem odd_map_inv {a : List ℕ} {n k : ℕ} {d : Sign} {r : List Sign}
    (hk : 3 ≤ k) (ho : Odd k) (hd : d ≠ .T)
    (ha : a ∈ parkingClass n (alt d (k-1) ++ d.flip :: r)) :
    oddRepair d k a ∈ parkingClass n (alt d.flip (k-1) ++ d.flip :: r) ∧
    oddRepairInv d k (oddRepair d k a) = a := by
  obtain ⟨hlen,hpark,henc⟩ := mem_parkingClass.mp ha
  obtain ⟨x,m,z,t,s,rfl,hk',hm,he,hmenc,hbd,hs⟩ := odd_data henc hk ho
  have hlenCore : (x :: (m ++ [z])).length = k := by simp; omega
  have ht : 0 < t := hpark.1 t (by simp)
  rw [oddRepair_append d k _ _ hlenCore, List.headD_cons, oddCore_cons_snoc]
  cases d
  · have hend := valley_ends x m z hm he hmenc
    have htz : t < z := compareSign_eq_D.mp hbd
    let b := thresholdRotation t x m z
    have hb : b.length = k := by simp [b,hk']
    have hbn : b ≠ [] := by intro he; simp [he] at hb; omega
    change b ++ t :: s ∈ parkingClass n (alt .D (k-1) ++ .D :: r) ∧
        oddRepairInv .A k (b ++ t::s) = (x :: (m ++ [z])) ++ t::s
    constructor
    · apply mem_parkingClass.mpr
      refine ⟨by simp only [List.length_append, hb, hlenCore] at hlen ⊢; exact hlen,
        thresholdRotation_parking t x m z _ ht htz hpark, ?_⟩
      rw [encode_append b (t::s) hbn (by simp), List.headD_cons, hs,
        thresholdRotation_flips t x m z hm he hmenc htz,
        compareSign_eq_D.mpr (thresholdRotation_last_gt t x m z hm htz hend.2),
        show k-1=m.length+1 by omega]
      simp [List.append_assoc]
    · rw [oddRepairInv_append .A k _ _ hb, List.headD_cons]
      change thresholdRotationInv t b ++ t::s = _
      rw [thresholdRotation_inv t x m z hm htz hend.1 hend.2]
  · have hend := peak_ends x m z hm he hmenc
    have hzt : z < t := compareSign_eq_A.mp hbd
    let b := rotation x m z
    have hb : b.length = k := by simp [b,hk']
    have hbn : b ≠ [] := by intro he; simp [he] at hb; omega
    change b ++ t :: s ∈ parkingClass n (alt .A (k-1) ++ .A :: r) ∧
        oddRepairInv .D k (b ++ t::s) = (x :: (m ++ [z])) ++ t::s
    constructor
    · apply mem_parkingClass.mpr
      refine ⟨by simp only [List.length_append, hb, hlenCore] at hlen ⊢; exact hlen,
        rotation_parking x m z _ hm hend.1 hpark, ?_⟩
      rw [encode_append b (t::s) hbn (by simp), List.headD_cons, hs,
        rotation_flips x m z hm he hmenc,
        compareSign_eq_A.mpr ((rotation_last_lt x m z hm hend.1 hend.2).trans hzt),
        show k-1=m.length+1 by omega]
      simp [List.append_assoc]
    · rw [oddRepairInv_append .D k _ _ hb, List.headD_cons]
      change rotationInv b ++ t::s = _
      rw [rotation_inv x m z hm hend.1 hend.2]
  · exact (hd rfl).elim

private theorem odd_miss_D {n k : ℕ} {r : List Sign}
    (hk : 3 ≤ k) (ho : Odd k) (hkn : k ≤ n)
    (a : List ℕ) (hmem : a ∈ parkingClass n (alt .A (k-1) ++ .D :: r)) :
    oddRepair .A k a ≠ altWitness .D n none := by
  intro himage
  obtain ⟨_,_,henc⟩ := mem_parkingClass.mp hmem
  obtain ⟨x,m,z,t,s,rfl,hk',hm,he,hmenc,_,_⟩ := odd_data henc hk ho
  have hlenCore : (x :: (m ++ [z])).length = k := by simp; omega
  have hlenOut : (thresholdRotation t x m z).length = k := by simp [hk']
  rw [oddRepair_append .A k _ _ hlenCore, List.headD_cons, oddCore_cons_snoc] at himage
  have hpref := congrArg (List.take k) himage
  change ((thresholdRotation t x m z) ++ t::s).take k =
    (altWitness .D n none).take k at hpref
  rw [List.take_left' hlenOut] at hpref
  have heq := take_altWitness_D_odd (n := n) (k := k) (by omega) hkn (Nat.odd_iff.mp ho)
  rw [← hpref] at heq
  have h := valley_ends x m z hm he hmenc
  exact thresholdRotation_ends_ne t x m z hm h.1 h.2 heq

private theorem odd_miss_A {n k : ℕ} {r : List Sign}
    (hk : 3 ≤ k) (ho : Odd k) (hkn : k ≤ n)
    (a : List ℕ) (hmem : a ∈ parkingClass n (alt .D (k-1) ++ .A :: r)) :
    oddRepair .D k a ≠ altWitness .A n (some (k-2)) := by
  intro himage
  obtain ⟨hlen,hpark,henc⟩ := mem_parkingClass.mp hmem
  obtain ⟨x,m,z,t,s,rfl,hk',hm,he,hmenc,_,_⟩ := odd_data henc hk ho
  have hlenCore : (x :: (m ++ [z])).length = k := by simp; omega
  have hlenOut : (rotation x m z).length = k := by simp [hk']
  rw [oddRepair_append .D k _ _ hlenCore, List.headD_cons, oddCore_cons_snoc] at himage
  have hpref := congrArg (List.take k) himage
  change ((rotation x m z) ++ t::s).take k =
    (altWitness .A n (some (k-2))).take k at hpref
  rw [List.take_left' hlenOut] at hpref
  obtain ⟨hleft,hright,hpen⟩ := take_altWitness_A_odd (n := n) hk hkn (Nat.odd_iff.mp ho)
  rw [← hpref] at hleft hright hpen
  have h := peak_ends x m z hm he hmenc
  have hR := rotation_ends_eq x m z hm h.1 h.2 (hleft.trans hright.symm)
  have hx : x = n := hR.2.symm.trans hpen
  have hz : z = n := hR.1.symm.trans hx
  have hc := hpark.not_two_max
  rw [hlen,hx,hz] at hc
  simp [List.count_cons] at hc

/-- Odd prefix repair removes the boundary defect. If its output is already
alternating, an explicit parking word witnesses failure of surjectivity. -/
theorem odd_binary_repair {n k : ℕ} {d : Sign} {r : List Sign}
    (hn : 3 ≤ n) (hk : 3 ≤ k) (ho : Odd k) (hkn : k < n) (hd : d ≠ .T) :
    let u := alt d (k-1) ++ d.flip::r
    let v := alt d.flip (k-1) ++ d.flip::r
    classSize n u ≤ classSize n v ∧
      (v = alt d.flip (n-1) → classSize n u < classSize n v) := by
  let u := alt d (k-1) ++ d.flip::r
  let v := alt d.flip (k-1) ++ d.flip::r
  change classSize n u ≤ classSize n v ∧
    (v = alt d.flip (n-1) → classSize n u < classSize n v)
  have hmap (a) (ha : a ∈ parkingClass n u) :
      oddRepair d k a ∈ parkingClass n v := (odd_map_inv hk ho hd ha).1
  have hinj : Set.InjOn (oddRepair d k) (parkingClass n u) := by
    intro a ha b hb he
    have h1 := (odd_map_inv hk ho hd ha).2
    have h2 := (odd_map_inv hk ho hd hb).2
    exact h1.symm.trans ((congrArg (oddRepairInv d k) he).trans h2)
  refine ⟨classSize_le_of_injection (oddRepair d k) hmap hinj, ?_⟩
  intro hv
  cases d
  · let b := altWitness .D n none
    have hb : b ∈ parkingClass n v := by
      refine mem_parkingClass.mpr ⟨length_altWitness _ _ _, parking_altWitness (by decide) hn _, ?_⟩
      rw [hv]
      exact encode_altWitness (by decide) hn _
    exact classSize_lt_of_injection _ hmap hinj b hb (odd_miss_D hk ho (Nat.le_of_lt hkn))
  · let b := altWitness .A n (some (k-2))
    have hb : b ∈ parkingClass n v := by
      refine mem_parkingClass.mpr ⟨length_altWitness _ _ _, parking_altWitness (by decide) hn _, ?_⟩
      rw [hv]
      exact encode_altWitness (by decide) hn _
    exact classSize_lt_of_injection _ hmap hinj b hb (odd_miss_A hk ho (Nat.le_of_lt hkn))
  · exact (hd rfl).elim

end ParkingFunctions
