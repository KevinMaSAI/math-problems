import MathProblems.ParkingFunctions.WordOps
import MathProblems.ParkingFunctions.Closure

namespace ParkingFunctions

/-- A peak-ended prefix is represented as `a :: (m ++ [z])`, with nonempty middle. -/
def rotation (a : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  if a < z then m ++ [z,a]
  else if z < a then z :: a :: m
  else m ++ [a,m.headD 0]

/-- The complementary valley-ended repair above a fixed positive threshold. -/
def thresholdRotation (t a : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  if a < z then z :: a :: m
  else if z < a then m ++ [z,a]
  else m ++ [t,z]

def rotationInv (b : List ℕ) : List ℕ :=
  let a := b.headD 0
  let z := b.getLastD 0
  let p := b.dropLast.getLastD 0
  if a < z then z :: b.dropLast
  else if z < a then b.tail ++ [a]
  else p :: (b.dropLast.dropLast ++ [p])

def thresholdRotationInv (t : ℕ) (b : List ℕ) : List ℕ :=
  let a := b.headD 0
  let z := b.getLastD 0
  if a < z then b.tail ++ [a]
  else if b.dropLast.getLastD 0 = t then z :: (b.dropLast.dropLast ++ [z])
  else z :: b.dropLast

@[simp] theorem length_rotation (a : ℕ) (m : List ℕ) (z : ℕ) :
    (rotation a m z).length = m.length+2 := by
  unfold rotation
  split <;> (try split) <;> simp

@[simp] theorem length_thresholdRotation (t a : ℕ) (m : List ℕ) (z : ℕ) :
    (thresholdRotation t a m z).length = m.length+2 := by
  unfold thresholdRotation
  split <;> (try split) <;> simp

private theorem headD_append_ne {l r : List ℕ} (h : l ≠ []) :
    (l ++ r).headD 0 = l.headD 0 := by
  cases l <;> simp_all

private theorem lastD_cons_ne (a : ℕ) {l : List ℕ} (h : l ≠ []) :
    (a :: l).getLastD 0 = l.getLastD 0 := by
  cases l <;> simp_all

private theorem midHead_mem {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l <;> simp_all

private theorem snoc_last (l : List ℕ) (a : ℕ) : (l ++ [a]).getLastD 0 = a :=
  List.getLastD_concat

private theorem snoc2_last (l : List ℕ) (a b : ℕ) : (l ++ [a,b]).getLastD 0 = b := by
  rw [show l ++ [a,b] = (l ++ [a]) ++ [b] by simp]
  exact snoc_last _ _

private theorem cons2_last (l : List ℕ) (a b : ℕ) (h : l ≠ []) :
    (a :: b :: l).getLastD 0 = l.getLastD 0 := by
  rw [lastD_cons_ne a (by simp), lastD_cons_ne b h]

private theorem snoc2_drop (l : List ℕ) (a b : ℕ) : (l ++ [a,b]).dropLast = l ++ [a] := by
  rw [List.dropLast_append_of_ne_nil (by simp : [a,b] ≠ [])]; rfl

private theorem snoc_drop (l : List ℕ) (a : ℕ) : (l ++ [a]).dropLast = l := by
  simp

private theorem alt_end_even (d : Sign) (m : ℕ) (h : Even m) :
    alt d (m+2) = alt d m ++ [d,d.flip] := by
  simpa using alt_append_even d m 2 h

private theorem encode_middle (a z : ℕ) (m : List ℕ) (hm : m ≠ []) :
    encode (a :: (m ++ [z])) =
      compareSign a (m.headD 0) :: (encode m ++ [compareSign (m.getLastD 0) z]) := by
  have hp := encode_append m [z] hm (by simp)
  have ha : encode (a :: (m ++ [z])) =
      compareSign a (m.headD 0) :: encode (m ++ [z]) := by
    cases m <;> simp_all
  rw [ha, hp]
  simp only [List.headD_cons, encode_singleton, List.append_nil]

private theorem encode_snoc2 (m : List ℕ) (a b : ℕ) (hm : m ≠ []) :
    encode (m ++ [a,b]) =
      encode m ++ [compareSign (m.getLastD 0) a, compareSign a b] := by
  rw [encode_append m [a,b] hm (by simp)]
  simp [List.append_assoc]

private theorem odd_middle_data (d : Sign) (a z : ℕ) (m : List ℕ)
    (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode (a :: (m ++ [z])) = alt d (m.length+1)) :
    compareSign a (m.headD 0) = d ∧ encode m = alt d.flip (m.length-1) ∧
      compareSign (m.getLastD 0) z = d.flip := by
  have hlen : 1 ≤ m.length := by cases m <;> simp_all
  have ha : alt d (m.length+1) =
      d :: (alt d.flip (m.length-1) ++ [d.flip]) := by
    rw [alt]
    congr 1
    nth_rw 1 [show m.length = (m.length-1)+1 by omega]
    rw [alt_append_even d.flip _ 1 he]
    simp
  rw [encode_middle a z m hm, ha] at henc
  obtain ⟨hfirst, hrest⟩ := List.cons.inj henc
  obtain ⟨hmid, hlast⟩ := List.append_inj' hrest (by simp)
  exact ⟨hfirst, hmid, List.cons.inj hlast |>.1⟩

private theorem encode_odd_snoc2 (d : Sign) (m : List ℕ) (a b : ℕ)
    (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode m = alt d (m.length-1))
    (h1 : compareSign (m.getLastD 0) a = d) (h2 : compareSign a b = d.flip) :
    encode (m ++ [a,b]) = alt d (m.length+1) := by
  rw [encode_snoc2 m a b hm, henc, h1, h2, ← alt_end_even d _ he]
  have hlen : 1 ≤ m.length := by cases m <;> simp_all
  congr 1
  omega

private theorem encode_odd_cons2 (d : Sign) (m : List ℕ) (a b : ℕ)
    (hm : m ≠ []) (henc : encode m = alt d (m.length-1))
    (h1 : compareSign a b = d) (h2 : compareSign b (m.headD 0) = d.flip) :
    encode (a :: b :: m) = alt d (m.length+1) := by
  have hlen : 1 ≤ m.length := by cases m <;> simp_all
  have hold : encode (a :: b :: m) = compareSign a b :: compareSign b (m.headD 0) :: encode m := by
    cases m <;> simp_all
  rw [hold, h1, h2, henc]
  rw [show m.length+1 = (m.length-1)+2 by omega]
  simp only [alt, Sign.flip_flip]

theorem rotation_flips (a : ℕ) (m : List ℕ) (z : ℕ)
    (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode (a :: (m ++ [z])) = alt .D (m.length+1)) :
    encode (rotation a m z) = alt .A (m.length+1) := by
  obtain ⟨h1,h2,h3⟩ := odd_middle_data .D a z m hm he henc
  have h1 : m.headD 0 < a := compareSign_eq_D.mp h1
  have h3 : m.getLastD 0 < z := compareSign_eq_A.mp h3
  unfold rotation
  split
  · rename_i hlt
    exact encode_odd_snoc2 .A m z a hm he h2 (compareSign_eq_A.mpr h3) (compareSign_eq_D.mpr hlt)
  · rename_i hnot
    split
    · rename_i hgt
      exact encode_odd_cons2 .A m z a hm h2 (compareSign_eq_A.mpr hgt) (compareSign_eq_D.mpr h1)
    · rename_i hnot'
      have ha : a = z := by omega
      exact encode_odd_snoc2 .A m a (m.headD 0) hm he h2
        (compareSign_eq_A.mpr (ha ▸ h3)) (compareSign_eq_D.mpr h1)

theorem thresholdRotation_flips (t a : ℕ) (m : List ℕ) (z : ℕ)
    (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode (a :: (m ++ [z])) = alt .A (m.length+1))
    (ht : t < z) :
    encode (thresholdRotation t a m z) = alt .D (m.length+1) := by
  obtain ⟨h1,h2,h3⟩ := odd_middle_data .A a z m hm he henc
  have h1 : a < m.headD 0 := compareSign_eq_A.mp h1
  have h3 : z < m.getLastD 0 := compareSign_eq_D.mp h3
  unfold thresholdRotation
  split
  · rename_i hlt
    exact encode_odd_cons2 .D m z a hm h2 (compareSign_eq_D.mpr hlt) (compareSign_eq_A.mpr h1)
  · rename_i hnot
    split
    · rename_i hgt
      exact encode_odd_snoc2 .D m z a hm he h2 (compareSign_eq_D.mpr h3) (compareSign_eq_A.mpr hgt)
    · exact encode_odd_snoc2 .D m t z hm he h2
        (by exact compareSign_eq_D.mpr (Nat.lt_trans ht h3)) (by simp [ht])

/-- The last output of the rotation lies strictly below the old final peak. -/
theorem rotation_last_lt (a : ℕ) (m : List ℕ) (z : ℕ)
    (hm : m ≠ []) (hfirst : m.headD 0 < a) (hlast : m.getLastD 0 < z) :
    (rotation a m z).getLastD 0 < z := by
  unfold rotation
  split
  · simpa only [snoc2_last]
  · rename_i hk
    split
    · simpa only [cons2_last m z a hm]
    · rename_i hk'
      simpa only [snoc2_last] using (show m.headD 0 < z by omega)

/-- The threshold repair stays strictly above the specified boundary. -/
theorem thresholdRotation_last_gt (t a : ℕ) (m : List ℕ) (z : ℕ)
    (hm : m ≠ []) (ht : t < z) (hlast : z < m.getLastD 0) :
    t < (thresholdRotation t a m z).getLastD 0 := by
  unfold thresholdRotation
  split
  · simpa only [cons2_last m z a hm] using Nat.lt_trans ht hlast
  · split
    · rename_i hgt
      simpa only [snoc2_last] using Nat.lt_trans ht hgt
    · simpa only [snoc2_last] using ht

/-- The branch selector can be reconstructed from the two image endpoints. -/
theorem rotation_end_compare (a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ [])
    (hfirst : m.headD 0 < a) (hlast : m.getLastD 0 < z) :
    compareSign ((rotation a m z).headD 0) ((rotation a m z).getLastD 0) = compareSign a z := by
  unfold rotation
  split
  · rename_i hlt
    simp only [headD_append_ne hm, snoc2_last]
    rw [compareSign_eq_A.mpr hfirst, compareSign_eq_A.mpr hlt]
  · rename_i hnot
    split
    · rename_i hgt
      simp only [List.headD_cons, cons2_last m z a hm]
      rw [compareSign_eq_D.mpr hlast, compareSign_eq_D.mpr hgt]
    · rename_i hnot'
      have ha : a = z := by omega
      rw [headD_append_ne hm, snoc2_last, ha]
      exact (compareSign_eq_T.mpr rfl).trans (compareSign_eq_T.mpr rfl).symm

theorem rotation_inv (a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ [])
    (hfirst : m.headD 0 < a) (hlast : m.getLastD 0 < z) :
    rotationInv (rotation a m z) = a :: (m ++ [z]) := by
  unfold rotation
  split
  · simp only [rotationInv, headD_append_ne hm, snoc2_last, snoc2_drop, ite_eq_left hfirst]
  · rename_i hn
    split
    · have hrev : ¬ z < m.getLastD 0 := by omega
      simp only [rotationInv, List.headD_cons, cons2_last m z a hm, ite_eq_right hrev, ite_eq_left hlast, List.tail_cons, List.cons_append]
    · rename_i hn'
      have ha : a = z := by omega
      simp only [rotationInv, headD_append_ne hm, snoc2_last, snoc2_drop, snoc_last,
        snoc_drop, ha, ite_eq_right (Nat.lt_irrefl _)]

theorem rotation_ends_eq (a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ [])
    (hfirst : m.headD 0 < a) (hlast : m.getLastD 0 < z)
    (heq : (rotation a m z).headD 0 = (rotation a m z).getLastD 0) :
    a = z ∧ (rotation a m z).dropLast.getLastD 0 = a := by
  have hcomp := rotation_end_compare a m z hm hfirst hlast
  have ha : a = z := compareSign_eq_T.mp (hcomp.symm.trans (compareSign_eq_T.mpr heq))
  simp [rotation, ha]

theorem thresholdRotation_ends_ne (t a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ [])
    (hfirst : a < m.headD 0) (hlast : z < m.getLastD 0) :
    (thresholdRotation t a m z).headD 0 ≠ (thresholdRotation t a m z).getLastD 0 := by
  unfold thresholdRotation
  split
  · simpa only [List.headD_cons, cons2_last m z a hm] using Nat.ne_of_lt hlast
  · rename_i hn
    split
    · simpa only [headD_append_ne hm, snoc2_last] using (Nat.ne_of_gt hfirst)
    · rename_i hn'
      have ha : a = z := by omega
      simpa only [headD_append_ne hm, snoc2_last, ha] using (Nat.ne_of_gt hfirst)

theorem thresholdRotation_inv (t a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ [])
    (ht : t < z) (hfirst : a < m.headD 0) (hlast : z < m.getLastD 0) :
    thresholdRotationInv t (thresholdRotation t a m z) = a :: (m ++ [z]) := by
  unfold thresholdRotation
  split
  · simp only [thresholdRotationInv, List.headD_cons, cons2_last m z a hm, ite_eq_left hlast, List.tail_cons, List.cons_append]
  · rename_i hn
    split
    · have hnot : ¬ m.headD 0 < a := by omega
      simp only [thresholdRotationInv, snoc2_last, headD_append_ne hm, snoc2_drop, snoc_last,
        ite_eq_right hnot, ite_eq_right (Nat.ne_of_gt ht)]
    · rename_i hn'
      have ha : a = z := by omega
      have hnot : ¬ m.headD 0 < z := by omega
      simp only [thresholdRotationInv, snoc2_last, headD_append_ne hm, snoc2_drop, snoc_last,
        snoc_drop, ite_eq_right hnot, ha, eq_self, ite_true]

/-- Extract endpoint comparisons from an odd peak-ended alternating prefix. -/
theorem peak_ends (a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode (a :: (m ++ [z])) = alt .D (m.length+1)) :
    m.headD 0 < a ∧ m.getLastD 0 < z := by
  obtain ⟨hl,_,hr⟩ := odd_middle_data .D a z m hm he henc
  exact ⟨compareSign_eq_D.mp hl, compareSign_eq_A.mp hr⟩

theorem valley_ends (a : ℕ) (m : List ℕ) (z : ℕ) (hm : m ≠ []) (he : Even (m.length-1))
    (henc : encode (a :: (m ++ [z])) = alt .A (m.length+1)) :
    a < m.headD 0 ∧ z < m.getLastD 0 := by
  obtain ⟨hl,_,hr⟩ := odd_middle_data .A a z m hm he henc
  exact ⟨compareSign_eq_A.mp hl, compareSign_eq_D.mp hr⟩

theorem rotation_parking (a : ℕ) (m : List ℕ) (z : ℕ) (s : List ℕ)
    (hm : m ≠ []) (hfirst : m.headD 0 < a) (h : IsParking ((a :: (m ++ [z])) ++ s)) :
    IsParking (rotation a m z ++ s) := by
  unfold rotation
  split
  · apply h.perm
    simpa [List.append_assoc] using
      (List.perm_middle (a := a) (l₁ := m ++ [z]) (l₂ := s)).symm
  · rename_i hn
    split
    · apply h.perm
      simpa [List.append_assoc] using
        (List.perm_middle (a := z) (l₁ := a :: m) (l₂ := s))
    · rename_i hn'
      have hpos : 0 < m.headD 0 := h.1 _ (by
        simp only [List.cons_append, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Or.inl (midHead_mem hm))))
      have ha : a = z := by omega
      have h0 : IsParking ((a :: m) ++ z :: s) := by simpa using h
      have hl := IsParking.lower h0 hpos (by omega : m.headD 0 ≤ z)
      apply hl.perm
      simpa [List.append_assoc] using
        (List.perm_middle (a := a) (l₁ := m) (l₂ := m.headD 0 :: s)).symm

theorem thresholdRotation_parking (t a : ℕ) (m : List ℕ) (z : ℕ)
    (s : List ℕ) (ht : 0 < t) (htz : t < z) (h : IsParking ((a :: (m ++ [z])) ++ s)) :
    IsParking (thresholdRotation t a m z ++ s) := by
  unfold thresholdRotation
  split
  · apply h.perm
    simpa [List.append_assoc] using
      (List.perm_middle (a := z) (l₁ := a :: m) (l₂ := s))
  · rename_i hn
    split
    · apply h.perm
      simpa [List.append_assoc] using
        (List.perm_middle (a := a) (l₁ := m ++ [z]) (l₂ := s)).symm
    · rename_i hn'
      have ha : a = z := by omega
      have h0 : IsParking ([] ++ a :: (m ++ [z] ++ s)) := by simpa using h
      have hl : IsParking (t :: (m ++ [z] ++ s)) := IsParking.lower h0 ht (by omega)
      apply hl.perm
      simpa [List.append_assoc] using (List.perm_middle (a := t) (l₁ := m) (l₂ := z :: s)).symm


/-- Every odd prefix with at least three entries has the required internal decomposition. -/
theorem odd_prefix_split (l : List ℕ) (hlen : 3 ≤ l.length) (ho : Odd l.length) :
    ∃ a m z, l = a :: (m ++ [z]) ∧ m ≠ [] ∧ Even (m.length-1) := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
    rcases List.eq_nil_or_concat l with hnil | ⟨m,z,rfl⟩
    · simp [hnil] at hlen
    · have hlen' : 1 ≤ m.length := by simp [List.concat_eq_append] at hlen; omega
      refine ⟨a,m,z,by simp [List.concat_eq_append], ?_, ?_⟩
      · intro hm
        simp [hm] at hlen'
      · rw [Nat.even_iff]
        simp only [List.concat_eq_append, List.length_cons, List.length_append,
          List.length_nil, Nat.odd_iff] at ho
        omega

end ParkingFunctions
