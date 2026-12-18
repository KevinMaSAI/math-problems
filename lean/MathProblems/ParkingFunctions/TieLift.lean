import MathProblems.ParkingFunctions.TieSplit
import MathProblems.ParkingFunctions.TieLocal
import MathProblems.ParkingFunctions.Witness

namespace ParkingFunctions

private def complexReplacement (k x : ℕ) (m : List ℕ) (z : ℕ) : List ℕ :=
  if k % 2 = 0 then tiePhi x m z else tiePsi x m z

@[simp] private theorem complex_length (k x : ℕ) (m : List ℕ) (z : ℕ) :
    (complexReplacement k x m z).length = m.length+3 := by
  unfold complexReplacement
  split <;> simp

@[simp] private theorem complex_head (k x : ℕ) (m : List ℕ) (z : ℕ) :
    (complexReplacement k x m z).headD 0 = x := by
  unfold complexReplacement
  split
  · exact tiePhi_head x m z
  · exact tiePsi_head x m z

private theorem complex_ne_nil (k x : ℕ) (m : List ℕ) (z : ℕ) :
    complexReplacement k x m z ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp at hl

private theorem getLastD_append_right (l r : List ℕ) (hr : r ≠ []) :
    (l ++ r).getLastD 0 = r.getLastD 0 := by
  have hh : r.getLast?.isSome = true := List.getLast?_isSome.mpr hr
  simp only [List.getLastD_eq_getLast?, List.getLast?_append]
  cases hq : r.getLast? with
  | none => rw [hq] at hh; contradiction
  | some v => simp

private theorem complex_last_boundary (k x : ℕ) (m : List ℕ) (z : ℕ)
    (hm : m.length = k)
    (henc : encode (x :: (m ++ [z])) = alt .A (k+1))
    (s : List ℕ) (r : List Sign) (hz : encode (z :: s) = r)
    (hbound : r = [] ∨ ∃ u, r = (if k%2=0 then Sign.A else Sign.D)::u) :
    encode ((complexReplacement k x m z).getLastD 0 :: s) = r := by
  have h : encode (x :: (m ++ [z])) = alt .A (m.length+1) := by simpa only [hm] using henc
  cases s with
  | nil => simpa using hz
  | cons y s =>
    simp only [encode_cons_cons] at hz ⊢
    rcases hbound with hr | ⟨u,hr⟩
    · rw [hr] at hz
      contradiction
    · rw [hr] at hz ⊢
      simp only [List.cons.injEq] at hz ⊢
      refine ⟨?_, hz.2⟩
      unfold complexReplacement
      split at ⊢
      · rename_i he
        have hc : compareSign z y = .A := by simpa only [ite_eq_left he] using hz.1
        have hzlt := compareSign_eq_A.mp hc
        have hm' : m.length%2=0 := hm ▸ he
        have hv := tiePhi_last x m z h hm'
        exact compareSign_eq_A.mpr (by omega)
      · rename_i he
        have hc : compareSign z y = .D := by simpa only [ite_eq_right he] using hz.1
        have hzgt := compareSign_eq_D.mp hc
        have hm' : m.length%2=1 := by omega
        have hv := tiePsi_last x m z h hm'
        exact compareSign_eq_D.mpr (by omega)

private def ComplexRel (p : List Sign) (k : ℕ) (a b : List ℕ) : Prop :=
  ∃ (l : List ℕ) (x : ℕ) (m : List ℕ) (z : ℕ) (s : List ℕ),
    l.length = p.length ∧ m.length = k ∧
    encode (x :: (m ++ [z])) = alt .A (k+1) ∧
    a = l ++ tiedSegment x m z ++ s ∧
    b = l ++ complexReplacement k x m z ++ s

/-- The repaired class has at least the source size, and strictly more when globally alternating. -/
theorem tie_complex_compare {n k : ℕ} {p r : List Sign}
    (hbound : r=[] ∨ ∃ u, r=(if k%2=0 then Sign.A else Sign.D)::u) :
    classSize n (p ++ .T::(alt .A (k+1) ++ r)) ≤ classSize n (p ++ alt .A (k+2) ++ r) ∧
      ((p ++ alt .A (k+2) ++ r = alt .A (n-1) ∨
        p ++ alt .A (k+2) ++ r = alt .D (n-1)) →
       classSize n (p ++ .T::(alt .A (k+1) ++ r)) < classSize n (p ++ alt .A (k+2) ++ r)) := by
  apply tie_class_compare (ComplexRel p k)
  · intro a ha
    obtain ⟨ha_len, ha_park, ha_enc⟩ := mem_parkingClass.mp ha
    obtain ⟨l,x,s,ha_s,hl,hp,hs⟩ := encode_split_tie ha_enc
    obtain ⟨m,z,s',hs_s,hm,hpre,hpost⟩ := encode_split_after hs (by simp [alt])
    have hmk : m.length = k := by simp at hm; omega
    have ha_eq : a = l ++ tiedSegment x m z ++ s' := by
      simpa only [tiedSegment, List.append_assoc, List.cons_append, List.nil_append] using
        ha_s.trans (congrArg (fun s : List ℕ => l ++ x::x::s) hs_s)
    let v := complexReplacement k x m z
    let b := l ++ v ++ s'
    refine ⟨b,mem_parkingClass.mpr ⟨?_,?_,?_⟩,l,x,m,z,s',hl,hmk,hpre,ha_eq,rfl⟩
    · simpa only [b,v,ha_eq,List.length_append,complex_length,tiedSegment_length] using ha_len
    · rw [ha_eq] at ha_park
      unfold b v complexReplacement
      split
      · exact tiePhi_parking _ _ _ _ _ ha_park
      · exact tiePsi_parking _ _ _ _ _ ha_park
    · have hv := complex_ne_nil k x m z
      have hlv : l++v ≠ [] := by simp [v,hv]
      have henc_v : encode v = alt .A (k+2) := by
        have he : encode (x :: (m ++ [z])) = alt .A (m.length+1) := by simpa only [hmk] using hpre
        unfold v complexReplacement
        split
        · rename_i hh
          simpa only [hmk] using tiePhi_encoding x m z he (by omega)
        · rename_i hh
          simpa only [hmk] using tiePsi_encoding x m z he (by omega)
      have hv_right := complex_last_boundary k x m z hmk hpre s' r hpost hbound
      rw [show b = (l++v)++s' from rfl, encode_append_right _ _ hlv,
        getLastD_append_right _ _ hv, encode_append_left _ _ hv]
      rw [show v.headD 0 = x from complex_head k x m z, hp, henc_v]
      exact congrArg (fun t => (p ++ alt .A (k+2)) ++ t) hv_right
  · intro a a' b _ _ ha ha'
    obtain ⟨l,x,m,z,s,hl,hm,he,ha,hb⟩ := ha
    obtain ⟨l',x',m',z',s',hl',hm',he',ha',hb'⟩ := ha'
    have hspl := List.append_inj (hb.symm.trans hb') (by simp [hl,hl',hm,hm'])
    have hprefix := List.append_inj hspl.1 (hl.trans hl'.symm)
    have hsegment : tiedSegment x m z = tiedSegment x' m' z' := by
      by_cases hk : k % 2=0
      · exact tiePhi_injective (by simpa only [complexReplacement, ite_eq_left hk] using hprefix.2)
      · apply tiePsi_injective
        · simpa only [hm] using he
        · simpa only [hm'] using he'
        · omega
        · omega
        · simpa only [complexReplacement, ite_eq_right hk] using hprefix.2
    rw [ha,ha',hprefix.1,hsegment,hspl.2]
  · intro halt
    have hex : ∃ b : List ℕ, b.length = n ∧ b.Nodup ∧ IsParking b ∧
        encode b = p ++ alt .A (k+2) ++ r := by
      rcases halt with he | he
      · rw [he]
        exact exists_alternating_permutation (d := .A) (by decide) n
      · rw [he]
        exact exists_alternating_permutation (d := .D) (by decide) n
    obtain ⟨b,hlen,hnodup,hpark,henc⟩ := hex
    refine ⟨b,mem_parkingClass.mpr ⟨hlen,hpark,henc⟩,?_⟩
    intro a _ hrel
    obtain ⟨l,x,m,z,s,_,_,_,_,hb⟩ := hrel
    rw [hb] at hnodup
    have hv := (List.nodup_append.mp (List.nodup_append.mp hnodup).1).2.1
    unfold complexReplacement at hv
    split at hv
    · exact tiePhi_not_nodup x m z hv
    · exact tiePsi_not_nodup x m z hv

end ParkingFunctions
