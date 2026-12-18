import MathProblems.ParkingFunctions.EvenRepair
import MathProblems.ParkingFunctions.Cardinality
import MathProblems.ParkingFunctions.Witness

namespace ParkingFunctions

private theorem headD_mem_nonempty {x : List ℕ} (hx : x ≠ []) : x.headD 0 ∈ x := by
  cases x with
  | nil => contradiction
  | cons a x => simp

private theorem headD_append_nonempty {a b : List ℕ} (ha : a ≠ []) :
    (a ++ b).headD 0 = a.headD 0 := by
  simp only [List.headD_eq_head?_getD, List.head?_append_of_ne_nil a ha]

private theorem witness_head (d : Sign) {n : ℕ} (hn : 0 < n) (s : Option ℕ) :
    (altWitness d n s).headD 0 =
      if isHigh d 0 then (if s = some 0 then n else 2) else 1 := by
  have hi : 0 < (altWitness d n s).length := by simpa
  rw [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact getElem_altWitness d n s 0 hi

private theorem even_repair_class_split {a : List ℕ} {n k : ℕ}
    {d : Sign} {r : List Sign}
    (ha : a ∈ parkingClass n (alt d (k-1) ++ d::r)) (hk : 2 ≤ k) :
    ∃ l v : List ℕ, l.length = k ∧ v ≠ [] ∧ a = l ++ v ∧
      encode l = alt d (k-1) ∧ compareSign (l.getLastD 0) (v.headD 0) = d ∧
      encode v = r := by
  obtain ⟨l, v, hl, hv, ha, hel, hb, hev⟩ := encode_split (mem_parkingClass.mp ha).2.2
  have heq := congrArg List.length hel
  simp only [length_encode, length_alt] at heq
  have hpos := List.length_pos_iff.mpr hl
  exact ⟨l, v, by omega, hv, ha, hel, hb, hev⟩

private theorem even_repair_class_map {a : List ℕ} {n k : ℕ}
    {d : Sign} {r : List Sign} (hk : 2 ≤ k) (he : Even k) (hd : d ≠ .T)
    (ha : a ∈ parkingClass n (alt d (k-1) ++ d::r)) :
    evenRepairAt d k a ∈ parkingClass n (alt d.flip (k-1) ++ d::r) := by
  obtain ⟨hN, hp, -⟩ := mem_parkingClass.mp ha
  obtain ⟨l, v, hl, hv, hsplit, hel, hbound, hev⟩ := even_repair_class_split ha hk
  have hperm := evenRepairAt_perm d k a
  apply mem_parkingClass.mpr
  refine ⟨hperm.length_eq.trans hN, hp.perm hperm.symm, ?_⟩
  obtain ⟨henc, hbd⟩ := evenRepair_spec hd (hl.symm ▸ hk) (hl.symm ▸ he)
    (hl.symm ▸ hel) hbound
  have hlen := (evenRepair_perm d (v.headD 0) l).length_eq.trans hl
  have hnz : evenRepair d (v.headD 0) l ≠ [] :=
    List.length_pos_iff.mp (by omega)
  rw [hsplit, evenRepairAt_of_append hl, encode_append _ _ hnz hv,
    henc, hbd, hev, hl]
  simp only [List.append_assoc, List.singleton_append]

private theorem even_repair_class_inj {n k : ℕ} {d : Sign} {r : List Sign}
    (hk : 2 ≤ k) :
    Set.InjOn (evenRepairAt d k)
      (parkingClass n (alt d (k-1) ++ d::r)) := by
  intro a ha b hb h
  obtain ⟨l, p, hl, _, rfl, _, hbp, _⟩ := even_repair_class_split ha hk
  obtain ⟨m, q, hm, _, rfl, _, hbq, _⟩ := even_repair_class_split hb hk
  exact evenRepairAt_inj_of_append hl hm hbp hbq h

private theorem even_repair_class_head {n k : ℕ} {d : Sign} {r : List Sign}
    (hk : 2 ≤ k) {a : List ℕ} (ha : a ∈ parkingClass n (alt d (k-1) ++ d::r)) :
    ((d = .A) → (evenRepairAt d k a).headD 0 < n) ∧
      ((d = .D) → 1 < (evenRepairAt d k a).headD 0) := by
  obtain ⟨hN, hp, -⟩ := mem_parkingClass.mp ha
  obtain ⟨l, v, hl, hv, rfl, hel, hbound, _⟩ := even_repair_class_split ha hk
  have hlen := (evenRepair_perm d (v.headD 0) l).length_eq.trans hl
  have hnz : evenRepair d (v.headD 0) l ≠ [] :=
    List.length_pos_iff.mp (by omega)
  have ht : v.headD 0 ∈ l ++ v := List.mem_append_right _ (headD_mem_nonempty hv)
  rw [evenRepairAt_of_append hl, headD_append_nonempty hnz]
  constructor
  · intro h
    rw [h] at hel hbound ⊢
    exact evenRepair_A_head_lt (hl.symm ▸ hk) (hl.symm ▸ hel) hbound
      (hN ▸ hp.le_length ht) (fun x hx => hN ▸ hp.le_length (List.mem_append_left _ hx))
  · intro h
    rw [h] at hel hbound ⊢
    exact evenRepair_D_one_lt_head (hl.symm ▸ hk) (hl.symm ▸ hel) hbound
      (hp.1 _ ht) (fun x hx => hp.1 _ (List.mem_append_left _ hx))

/-- Even-prefix binary repair never decreases the class size. When the
resulting encoding is globally alternating, the comparison is strict. -/
theorem even_binary_repair {n k : ℕ} {d : Sign} {r : List Sign}
    (hn : 3 ≤ n) (hk : 2 ≤ k) (he : Even k) (_hkn : k < n) (hd : d ≠ .T) :
    let u := alt d (k-1) ++ d::r
    let v := alt d.flip (k-1) ++ d::r
    classSize n u ≤ classSize n v ∧
      (v = alt d.flip (n-1) → classSize n u < classSize n v) := by
  intro u v
  have hf : ∀ a ∈ parkingClass n u, evenRepairAt d k a ∈ parkingClass n v :=
    fun a ha => even_repair_class_map hk he hd ha
  have hi : Set.InjOn (evenRepairAt d k) (parkingClass n u) :=
    even_repair_class_inj hk
  refine ⟨classSize_le_of_injection _ hf hi, ?_⟩
  intro hv
  cases d with
  | A =>
    let w := altWitness .D n (some 0)
    have hp : IsParking w := parking_altWitness (by decide) hn (some 0)
    have hw : w ∈ parkingClass n v :=
      mem_parkingClass.mpr ⟨length_altWitness _ _ _, hp,
        (encode_altWitness (by decide) hn _).trans hv.symm⟩
    have hwh : w.headD 0 = n := by
      rw [show w = altWitness .D n (some 0) from rfl, witness_head _ (by omega)]
      rfl
    refine classSize_lt_of_injection _ hf hi w hw ?_
    intro a ha h
    have hbad := (even_repair_class_head hk ha).1 rfl
    rw [h, hwh] at hbad
    omega
  | D =>
    let w := altWitness .A n none
    have hp : IsParking w := parking_altWitness (by decide) hn none
    have hw : w ∈ parkingClass n v :=
      mem_parkingClass.mpr ⟨length_altWitness _ _ _, hp,
        (encode_altWitness (by decide) hn _).trans hv.symm⟩
    have hwh : w.headD 0 = 1 := by
      rw [show w = altWitness .A n none from rfl, witness_head _ (by omega)]
      rfl
    refine classSize_lt_of_injection _ hf hi w hw ?_
    intro a ha h
    have hbad := (even_repair_class_head hk ha).2 rfl
    rw [h, hwh] at hbad
    omega
  | T => exact (hd rfl).elim

end ParkingFunctions
