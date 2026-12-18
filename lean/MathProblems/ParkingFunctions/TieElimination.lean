import MathProblems.ParkingFunctions.TieLift

namespace ParkingFunctions

private def RaiseTie (j : ℕ) (a b : List ℕ) : Prop :=
  ∃ l x s, l.length = j ∧ a = l ++ x :: x :: s ∧ b = l ++ x :: (x+1) :: s

private theorem raiseTie_inj {j : ℕ} {a a' b : List ℕ}
    (h : RaiseTie j a b) (h' : RaiseTie j a' b) : a = a' := by
  obtain ⟨l,x,s,hl,ha,hb⟩ := h
  obtain ⟨l',x',s',hl',ha',hb'⟩ := h'
  obtain ⟨rfl, he⟩ := List.append_inj (hb.symm.trans hb') (hl.trans hl'.symm)
  obtain ⟨rfl, he⟩ := List.cons.inj he
  obtain ⟨_, rfl⟩ := List.cons.inj he
  exact ha.trans ha'.symm

private theorem encode_raise_tail {x : ℕ} {s : List ℕ} {r : List Sign}
    (h : encode (x :: s) = r) (hr : r = [] ∨ ∃ u, r = .D :: u) :
    encode (x :: (x+1) :: s) = .A :: r := by
  rw [encode_cons_cons, compareSign_eq_A.mpr (by omega)]
  congr 1
  cases s with
  | nil => simpa using h
  | cons y s =>
    rw [encode_cons_cons] at h ⊢
    rcases hr with rfl | ⟨u,rfl⟩
    · simp at h
    · obtain ⟨hd, hu⟩ := List.cons.inj h
      have hy := compareSign_eq_D.mp hd
      rw [compareSign_eq_D.mpr (by omega), hu]

/-- The terminal tie and a tie immediately followed by a descent are repaired
by increasing just the second copy of the repeated preference. -/
theorem tie_raise_compare {n : ℕ} (hn : 3 ≤ n) (p r : List Sign)
    (hr : r = [] ∨ ∃ u, r = .D :: u) :
    classSize n (p ++ .T :: r) ≤ classSize n (p ++ .A :: r) ∧
      ((p ++ .A :: r = alt .A (n-1) ∨ p ++ .A :: r = alt .D (n-1)) →
        classSize n (p ++ .T :: r) < classSize n (p ++ .A :: r)) := by
  apply tie_class_compare (RaiseTie p.length)
  · intro a ha
    obtain ⟨han,hpa,hw⟩ := mem_parkingClass.mp ha
    obtain ⟨l,x,s,ha,hl,hpre,hpost⟩ := encode_split_tie hw
    let b := l ++ x :: (x+1) :: s
    refine ⟨b, mem_parkingClass.mpr ⟨?_,?_,?_⟩, ⟨l,x,s,hl,ha,rfl⟩⟩
    · simpa only [b, ha, List.length_append, List.length_cons] using han
    · have hpa' : IsParking ((l ++ [x]) ++ x :: s) := by
        simpa [ha, List.append_assoc] using hpa
      have hp' := hpa'.raise (by simp)
      simpa [b, List.append_assoc] using hp'
    · rw [show b = l ++ x :: (x+1) :: s from rfl, encode_overlap, hpre, encode_raise_tail hpost hr]
  · intro a a' b _ _
    exact raiseTie_inj
  · intro hv
    obtain ⟨d,hd,he⟩ : ∃ d : Sign, d ≠ .T ∧ alt d (n-1) = p ++ .A::r := by
      rcases hv with h | h
      · exact ⟨.A,by decide,h.symm⟩
      · exact ⟨.D,by decide,h.symm⟩
    let b := altWitness d n (some (p.length+1))
    refine ⟨b, mem_parkingClass.mpr ⟨by simp [b], parking_altWitness hd hn _, (encode_altWitness hd hn _).trans he⟩, ?_⟩
    intro a ha hrel
    obtain ⟨l,x,s,hl,_,hb⟩ := hrel
    have hi : p.length < b.length := by rw [hb, List.length_append]; simp only [List.length_cons]; omega
    have hj : p.length + 1 < b.length := by rw [hb, List.length_append]; simp only [List.length_cons]; omega
    obtain ⟨h1, h2⟩ := altWitness_ascent_spike hd he hi hj
    have hg0 : b[p.length]? = some 1 :=
      (List.getElem?_eq_getElem hi).trans (congrArg some h1)
    have hg1 : b[p.length+1]? = some n :=
      (List.getElem?_eq_getElem hj).trans (congrArg some h2)
    rw [hb, List.getElem?_append_right (by omega),
      show p.length - l.length = 0 by omega] at hg0
    rw [hb, List.getElem?_append_right (by omega),
      show p.length + 1 - l.length = 1 by omega] at hg1
    simp at hg0 hg1
    omega

private theorem alt_last_asc (k : ℕ) :
    (alt .A (k+1)).getLastD .T = if k%2=0 then .A else .D := by
  by_cases he : k%2=0
  · have hk : Even k := Nat.even_iff.mpr he
    rw [alt_snoc_even _ _ hk, List.getLastD_concat]
    simp [he]
  · have hk : Odd k := Nat.odd_iff.mpr (by omega)
    rw [alt_snoc_odd _ _ hk, List.getLastD_concat]
    simp [he]

/-- Select the longest alternating continuation after the tie. -/
theorem tie_complex_plan (t : List Sign) (ht : .T ∉ .A :: t) :
    ∃ k u, .A :: t = alt .A (k+1) ++ u ∧
      (u = [] ∨ ∃ v, u = (if k%2=0 then .A else .D) :: v) := by
  rcases cons_alt_or_first_defect .A t ht with h | ⟨q,c,v,hq,hqa,hqc,_,hv⟩
  · exact ⟨t.length, [], by simpa using h, Or.inl rfl⟩
  · have hqn : q.length - 1 + 1 = q.length := by
      have := List.length_pos_iff.mpr hq
      omega
    have hqa' : q = alt .A (q.length - 1 + 1) := by simpa only [hqn] using hqa
    have hc := hqc.symm.trans (congrArg (fun a => a.getLastD .T) hqa')
    rw [alt_last_asc] at hc
    refine ⟨q.length-1,c::v,?_,Or.inr ⟨v,by rw [← hc]⟩⟩
    exact hv.trans (congrArg (· ++ c :: v) hqa')

private theorem tie_count_alt (d : Sign) (hd : d ≠ .T) (k : ℕ) :
    (alt d k).count .T = 0 := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    have hf : d.flip ≠ .T := by cases d <;> simp_all
    rw [alt, List.count_cons, ih _ hf]
    simp [hd]

/-- Eliminate exactly one tie. The comparison is strict when the repaired
encoding is already globally alternating. -/
theorem tie_repair_exact
    {n : ℕ} (hn : 3 ≤ n) (w : List Sign) (_hw : w.length = n-1) (ht : .T ∈ w) :
    ∃ v : List Sign, v.length = w.length ∧ v.count .T + 1 = w.count .T ∧
      classSize n w ≤ classSize n v ∧
      ((v = alt .A (n-1) ∨ v = alt .D (n-1)) → classSize n w < classSize n v) := by
  obtain ⟨p,r,rfl,hnot⟩ := rightmost_tie ht
  have raise (hr : r = [] ∨ ∃ u, r = .D::u) :
      ∃ v : List Sign, v.length = (p ++ .T :: r).length ∧
        v.count .T + 1 = (p ++ .T :: r).count .T ∧
        classSize n (p ++ .T :: r) ≤ classSize n v ∧
        ((v = alt .A (n-1) ∨ v = alt .D (n-1)) → classSize n (p ++ .T :: r) < classSize n v) := by
    obtain ⟨hweak,hstrict⟩ := tie_raise_compare hn p r hr
    refine ⟨p ++ .A :: r, by simp, ?_, hweak, hstrict⟩
    simp [List.count_append, Nat.add_assoc]
  cases r with
  | nil => exact raise (Or.inl rfl)
  | cons c t =>
    cases c with
    | D => exact raise (Or.inr ⟨t, rfl⟩)
    | T => exact (hnot (by simp)).elim
    | A =>
      obtain ⟨k, u, he, hu⟩ := tie_complex_plan t hnot
      rw [he]
      obtain ⟨hweak,hstrict⟩ := tie_complex_compare (n := n) (k := k) (p := p) (r := u) hu
      refine ⟨p ++ alt .A (k+2) ++ u, ?_, ?_, hweak, hstrict⟩
      · simp
      · simp only [List.count_append, List.count_cons,
          tie_count_alt .A (by decide) (k+1), tie_count_alt .A (by decide) (k+2)]
        simp [Nat.add_assoc]

theorem tie_repair {n : ℕ} (hn : 3 ≤ n) (w : List Sign)
    (hw : w.length = n-1) (ht : .T ∈ w) :
    ∃ v : List Sign, v.length = w.length ∧ v.count .T < w.count .T ∧
      classSize n w ≤ classSize n v ∧
      ((v = alt .A (n-1) ∨ v = alt .D (n-1)) → classSize n w < classSize n v) := by
  obtain ⟨v, hlen, hcount, hweak, hstrict⟩ := tie_repair_exact hn w hw ht
  exact ⟨v, hlen, by omega, hweak, hstrict⟩

end ParkingFunctions
