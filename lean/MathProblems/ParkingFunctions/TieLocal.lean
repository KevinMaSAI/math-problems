import MathProblems.ParkingFunctions.Closure

namespace ParkingFunctions

/-- The segment from the selected tie to the end of its alternating continuation. -/
def tiedSegment (x : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  x :: x :: (m ++ [z])

/-- Move the redundant copy of the first entry to the end, where it is lowered if needed. -/
def tiePhi (x : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  (x :: (m ++ [z])) ++ [min x ((x :: m).getLastD 0)]

/-- Repair the tie when the alternating continuation ends with a descent. -/
def tiePsi (x : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  if z < x then (x :: (m ++ [z])) ++ [x]
  else if x < z then x :: z :: x :: m
  else (x :: (m ++ [x])) ++ [x+1]

@[simp] theorem tiedSegment_length (x : ℕ) (m : List ℕ) (z : ℕ) :
    (tiedSegment x m z).length = m.length+3 := by simp [tiedSegment]

@[simp] theorem tiePhi_length (x : ℕ) (m : List ℕ) (z : ℕ) :
    (tiePhi x m z).length = m.length+3 := by simp [tiePhi, Nat.add_assoc]

@[simp] theorem tiePsi_length (x : ℕ) (m : List ℕ) (z : ℕ) :
    (tiePsi x m z).length = m.length+3 := by
  unfold tiePsi
  split
  · simp [Nat.add_assoc]
  · split <;> simp [Nat.add_assoc]

@[simp] theorem tiePhi_head (x : ℕ) (m : List ℕ) (z : ℕ) :
    (tiePhi x m z).headD 0 = x := rfl

@[simp] theorem tiePsi_head (x : ℕ) (m : List ℕ) (z : ℕ) :
    (tiePsi x m z).headD 0 = x := by unfold tiePsi; split <;> simp; split <;> rfl

private theorem tieEncodeSnoc (a : List ℕ) (z : ℕ) (ha : a ≠ []) :
    encode (a ++ [z]) = encode a ++ [compareSign (a.getLastD 0) z] := by
  induction a with
  | nil => exact (ha rfl).elim
  | cons x a ih =>
    cases a with
    | nil => rfl
    | cons y a =>
      simp only [List.cons_append, encode_cons_cons]
      simpa only [List.cons_append, List.getLastD_eq_getLast?, List.getLast?_cons_cons] using congrArg (List.cons (compareSign x y)) (ih (by simp))

private theorem tieAltSnoc (d : Sign) (n : ℕ) :
    alt d (n+1) = alt d n ++ [if n%2=0 then d else d.flip] := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    have hflip := ih d.flip
    change d :: alt d.flip (n+1) = (d :: alt d.flip n) ++ [_]
    rw [hflip, List.cons_append]
    by_cases h : n%2=0
    · have h' : (n+1)%2≠0 := by omega
      simp only [ite_eq_left, ite_eq_right, h, h', Sign.flip_flip, if_false, if_true]
    · have h' : (n+1)%2=0 := by omega
      simp only [ite_eq_left, ite_eq_right, h, h', Sign.flip_flip, if_false, if_true]

private theorem tieInitial (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1)) :
    x < (m ++ [z]).headD 0 := by
  cases m with
  | nil => simpa using congrArg (fun l : List Sign => l.headD .T) h
  | cons y m => simpa using congrArg (fun l : List Sign => l.headD .T) h

private theorem tieTerminal (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1)) :
    compareSign ((x :: m).getLastD 0) z = if m.length%2=0 then .A else .D := by
  have hs := tieEncodeSnoc (x::m) z (by simp)
  rw [tieAltSnoc] at h
  have hn := congrArg (fun l : List Sign => l.getLastD .T) (hs.symm.trans h)
  simpa only [List.getLastD_concat, Sign.flip] using hn

private theorem tiePrefixEncoding (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1)) :
    encode (x::m) = alt .A m.length := by
  rw [tieAltSnoc] at h
  have hs := tieEncodeSnoc (x::m) z (by simp)
  exact List.append_inj_left' (hs.symm.trans h) rfl

theorem tiePhi_last (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 0) :
    (tiePhi x m z).getLastD 0 < z := by
  have hlt : (x :: m).getLastD 0 < z := compareSign_eq_A.mp (by simpa [hm] using tieTerminal x m z h)
  change ((x :: m ++ [z]) ++ [_]).getLastD 0 < z
  rw [List.getLastD_concat]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) hlt

theorem tiePhi_encoding (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 0) : encode (tiePhi x m z) = alt .A (m.length+2) := by
  let y := min x ((x::m).getLastD 0)
  change encode ((x :: (m ++ [z])) ++ [y]) = _
  have hlt : y < z := by simpa only [tiePhi, List.getLastD_concat] using tiePhi_last x m z h hm
  have hf : (m.length+1)%2 ≠ 0 := by omega
  rw [tieEncodeSnoc _ _ (by simp), h, tieAltSnoc .A (m.length+1)]
  rw [show (x :: (m ++ [z])).getLastD 0 = z from List.getLastD_concat (l := x::m)]
  simp only [ite_eq_right hf, Sign.flip, compareSign_eq_D.mpr hlt]

private theorem tiePsi_middle_nonempty (m : List ℕ) (hm : m.length % 2 = 1) : m ≠ [] := by
  rintro rfl
  simp at hm

private theorem tiePsi_peak (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 1) :
    z < m.getLastD 0 := by
  have hh : z < (x :: m).getLastD 0 := compareSign_eq_D.mp (by simpa [hm] using tieTerminal x m z h)
  cases m with
  | nil => simp at hm
  | cons a m => exact hh

theorem tiePsi_last (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 1) :
    z < (tiePsi x m z).getLastD 0 := by
  unfold tiePsi
  split
  · rename_i hzx
    change z < ((x :: (m ++ [z])) ++ [x]).getLastD 0
    simpa only [List.getLastD_concat] using hzx
  · rename_i hzx
    split
    · have hh := tiePsi_peak x m z h hm
      cases m with
      | nil => simp at hm
      | cons a m => exact hh
    · rename_i hxz
      change z < ((x :: (m ++ [x])) ++ [x+1]).getLastD 0
      rw [List.getLastD_concat]
      omega

theorem tiePsi_encoding (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 1) : encode (tiePsi x m z) = alt .A (m.length+2) := by
  unfold tiePsi
  split
  · rename_i hzx
    change encode ((x :: (m ++ [z])) ++ [x]) = _
    have hh : (x :: (m ++ [z])).getLastD 0 = z :=
      List.getLastD_concat (l := x :: m)
    rw [tieEncodeSnoc _ _ (by simp), h, hh, tieAltSnoc .A (m.length+1)]
    have hv : (m.length+1)%2=0 := by omega
    simp [hv, compareSign_eq_A.mpr hzx]
  · rename_i hzx
    split
    · rename_i hxz
      simp only [encode_cons_cons, compareSign_eq_A.mpr hxz, compareSign_eq_D.mpr hxz]
      rw [tiePrefixEncoding x m z h]
      rfl
    · rename_i hxz
      have heq : z = x := by omega
      subst z
      change encode ((x :: (m ++ [x])) ++ [x+1]) = _
      have hh : (x :: (m ++ [x])).getLastD 0 = x :=
        List.getLastD_concat (l := x :: m)
      rw [tieEncodeSnoc _ _ (by simp), h, hh, tieAltSnoc .A (m.length+1)]
      have hv : (m.length+1)%2=0 := by omega
      simp [hv, compareSign_eq_A.mpr (Nat.lt_succ_self x)]

private def phiInverse (b : List ℕ) : List ℕ :=
  b.headD 0 :: b.headD 0 :: b.tail.dropLast

private theorem phiInverse_eq (x : ℕ) (m : List ℕ) (z : ℕ) :
    phiInverse (tiePhi x m z) = tiedSegment x m z := by
  simp [phiInverse, tiePhi, tiedSegment]

theorem tiePhi_injective {x x' : ℕ} {m m' : List ℕ} {z z' : ℕ}
    (h : tiePhi x m z = tiePhi x' m' z') :
    tiedSegment x m z = tiedSegment x' m' z' := by
  simpa only [phiInverse_eq] using congrArg phiInverse h

private def psiInverse (b : List ℕ) : List ℕ :=
  let x := b.headD 0
  let y := b.tail.headD 0
  let v := b.getLastD 0
  if v = x then x :: x :: b.tail.dropLast
  else if y < v then x :: x :: (b.drop 3 ++ [y])
  else x :: x :: (b.tail.dropLast.dropLast ++ [x])

private theorem psiInverse_eq (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (hm : m.length % 2 = 1) :
    psiInverse (tiePsi x m z) = tiedSegment x m z := by
  have hf := tieInitial x m z h
  have hp := tiePsi_peak x m z h hm
  unfold tiePsi
  split
  · rw [psiInverse, List.getLastD_concat]
    simp [tiedSegment]
  · rename_i hzx
    split
    · rename_i hxz
      cases m with
      | nil => simp at hm
      | cons q m =>
        have ha : (x::z::x::q::m).getLastD 0 = (q::m).getLastD 0 := rfl
        have hn : (q::m).getLastD 0 ≠ x := by omega
        rw [psiInverse, ha]
        change (if (q::m).getLastD 0 = x then _ else if z < (q::m).getLastD 0 then _ else _) = _
        rw [ite_eq_right hn, ite_eq_left hp]
        rfl
    · rename_i hxz
      have he : z=x := by omega
      subst z
      cases m with
      | nil => simp at hm
      | cons q m =>
        have hq : ¬ q < x+1 := by simpa using (show ¬ q < x+1 from by change x < q at hf; omega)
        rw [psiInverse, List.getLastD_concat]
        change (if x+1 = x then _ else if q < x+1 then _ else _) = _
        rw [ite_eq_right (by omega), ite_eq_right hq]
        change x :: x :: ((((q :: m) ++ [x]) ++ [x+1]).dropLast.dropLast ++ [x]) =
          x :: x :: ((q::m) ++ [x])
        rw [List.dropLast_concat, List.dropLast_concat]

theorem tiePsi_injective {x x' : ℕ} {m m' : List ℕ} {z z' : ℕ}
    (h : encode (x :: (m ++ [z])) = alt .A (m.length+1))
    (h' : encode (x' :: (m' ++ [z'])) = alt .A (m'.length+1))
    (hm : m.length % 2 = 1) (hm' : m'.length % 2 = 1)
    (heq : tiePsi x m z = tiePsi x' m' z') :
    tiedSegment x m z = tiedSegment x' m' z' := by
  simpa only [psiInverse_eq x m z h hm, psiInverse_eq x' m' z' h' hm'] using congrArg psiInverse heq

private theorem tieGetLastMem (x : ℕ) (m : List ℕ) : (x::m).getLastD 0 ∈ x::m := by
  cases m with
  | nil => simp
  | cons a m =>
    rw [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_cons, Option.getD_some]
    exact List.mem_cons_of_mem x (by simpa only [List.getLastD_eq_getLast?] using
      (List.getLastD_mem_cons (l := m) (a := a)))

theorem tiePhi_not_nodup (x : ℕ) (m : List ℕ) (z : ℕ) : ¬ (tiePhi x m z).Nodup := by
  let y := min x ((x :: m).getLastD 0)
  have hh : y ∈ x :: m := by
    dsimp [y]
    rcases Nat.le_total x ((x :: m).getLastD 0) with h | h
    · rw [Nat.min_eq_left h]; simp
    · rw [Nat.min_eq_right h]
      exact tieGetLastMem x m
  change ¬ ((x :: (m ++ [z])) ++ [y]).Nodup
  intro hp
  have := List.nodup_append.mp hp
  exact this.2.2 y (by simpa only [List.cons_append] using List.mem_append_left [z] hh)
    y (by simp) rfl

theorem tiePsi_not_nodup (x : ℕ) (m : List ℕ) (z : ℕ) : ¬ (tiePsi x m z).Nodup := by
  unfold tiePsi
  split
  · simp [List.nodup_append]
  · split
    · simp
    · simp [List.nodup_append]

theorem tiePhi_parking (p r : List ℕ) (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : IsParking (p ++ tiedSegment x m z ++ r)) :
    IsParking (p ++ tiePhi x m z ++ r) := by
  let y := min x ((x::m).getLastD 0)
  have hy1 : 0 < x := h.1 _ (by simp [tiedSegment])
  have hy2 : 0 < (x::m).getLastD 0 := h.1 _ (by
    apply List.mem_append_left
    apply List.mem_append_right
    unfold tiedSegment
    apply List.mem_cons_of_mem
    exact List.mem_append_left [z] (tieGetLastMem x m))
  have hy : 0 < y := by dsimp [y]; omega
  have hx : IsParking ((p ++ [x]) ++ x :: (m ++ [z] ++ r)) := by
    simpa only [tiedSegment, List.append_assoc, List.cons_append, List.nil_append] using h
  have hp := hx.lower (y := y) hy (Nat.min_le_left ..)
  apply hp.perm
  have hmove : (y :: (m ++ [z])).Perm ((m ++ [z]) ++ [y]) :=
    (List.perm_append_singleton _ _).symm
  simpa only [tiePhi, y, List.cons_append, List.append_assoc, List.nil_append] using
    ((hmove.append_right r).append_left (p ++ [x]))

theorem tiePsi_parking (p r : List ℕ) (x : ℕ) (m : List ℕ) (z : ℕ)
    (h : IsParking (p ++ tiedSegment x m z ++ r)) :
    IsParking (p ++ tiePsi x m z ++ r) := by
  unfold tiePsi
  split
  · apply h.perm
    have hmove : (x :: (m ++ [z])).Perm ((m ++ [z]) ++ [x]) :=
      (List.perm_append_singleton _ _).symm
    exact ((hmove.cons x).append_left p).append_right r
  · rename_i hzx
    split
    · apply h.perm
      have hmove : ((x :: m) ++ [z]).Perm (z :: x :: m) :=
        List.perm_append_singleton _ _
      exact ((hmove.cons x).append_left p).append_right r
    · rename_i hxz
      have he : z = x := by omega
      subst z
      have h' : IsParking ((p ++ [x]) ++ x :: (m ++ [x] ++ r)) := by
        simpa only [tiedSegment, List.append_assoc, List.cons_append, List.nil_append] using h
      have hp := h'.raise (by simp)
      apply hp.perm
      have hmove : ((x+1) :: (m ++ [x])).Perm ((m ++ [x]) ++ [x+1]) :=
        (List.perm_append_singleton _ _).symm
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using
        ((hmove.append_right r).append_left (p ++ [x]))

end ParkingFunctions
