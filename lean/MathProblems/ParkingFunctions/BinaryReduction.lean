import MathProblems.ParkingFunctions.ClassificationCore
import MathProblems.ParkingFunctions.EvenBinary
import MathProblems.ParkingFunctions.OddRepair

namespace ParkingFunctions

private theorem headD_alt_positive (d e : Sign) {m : ℕ} (hm : 0 < m) :
    (alt d m).headD e = d := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem last_alt_of_odd (d : Sign) {m : ℕ} (hm : Odd m) :
    (alt d m).getLastD .T = d := by
  cases m with
  | zero => simp at hm
  | succ m =>
    have he : Even m := by
      simp only [Nat.odd_iff, Nat.even_iff] at hm ⊢
      omega
    rw [alt_snoc_even d m he, List.getLastD_concat]

private theorem last_alt_of_even_pos (d : Sign) {m : ℕ} (hm : Even m) (hpos : 0 < m) :
    (alt d m).getLastD .T = d.flip := by
  cases m with
  | zero => omega
  | succ m =>
    have ho : Odd m := by
      simp only [Nat.odd_iff, Nat.even_iff] at hm ⊢
      omega
    rw [alt_snoc_odd d m ho, List.getLastD_concat]

/-- Same-direction equality once the fixed first-defect target is alternating. -/
private theorem alternating_target (n m : ℕ) (hn : 1 < n) (hm : 0 < m)
    (d c : Sign) (r : List Sign) (h : IsAlternating n (alt d m ++ c::r)) :
    alt d m ++ c::r = alt d (n-1) := by
  have hfst : (alt d m ++ c::r).headD .T = d := by
    cases m with
    | zero => omega
    | succ m => rfl
  rcases h with h | h
  · have he := congrArg (fun x : List Sign => x.headD .T) h
    rw [hfst, headD_alt_positive _ _ (by omega)] at he
    simpa only [he] using h
  · have he := congrArg (fun x : List Sign => x.headD .T) h
    rw [hfst, headD_alt_positive _ _ (by omega)] at he
    simpa only [he] using h

/-- Assemble the fixed-target binary repair from the two parity-specific injections. -/
theorem binary_repair_of_parities {n : ℕ}
    (even : ∀ {k : ℕ} {d : Sign} {r : List Sign},
        2 ≤ k → Even k → k < n → d ≠ .T →
        let u := alt d (k-1) ++ d::r
        let v := alt d.flip (k-1) ++ d::r
        classSize n u ≤ classSize n v ∧
          (v = alt d.flip (n-1) → classSize n u < classSize n v))
    (odd : ∀ {k : ℕ} {d : Sign} {r : List Sign},
        3 ≤ k → Odd k → k < n → d ≠ .T →
        let u := alt d (k-1) ++ d.flip::r
        let v := alt d.flip (k-1) ++ d.flip::r
        classSize n u ≤ classSize n v ∧
          (v = alt d.flip (n-1) → classSize n u < classSize n v))
    (hn : 3 ≤ n)
    (w : List Sign) (hw : w.length = n-1) (hbin : .T ∉ w) (ha : ¬ IsAlternating n w) :
    ∃ v : List Sign, v.length = n-1 ∧ .T ∉ v ∧ defect v < defect w ∧
      classSize n w ≤ classSize n v ∧
      (IsAlternating n v → classSize n w < classSize n v) := by
  cases w with
  | nil => simp at hw; omega
  | cons d l =>
    have hd : d ≠ .T := fun he => hbin (by rw [he]; simp)
    rcases cons_alt_or_first_defect d l hbin with halt | ⟨p,c,r,hp,hpa,hpc,hc,hdec⟩
    · exfalso
      have he : l.length+1 = n-1 := hw
      rw [he] at halt
      cases d
      · exact ha (Or.inl halt)
      · exact ha (Or.inr halt)
      · exact hd rfl
    · have hpos : 0 < p.length := List.length_pos_iff.mpr hp
      have hlt : p.length+1 < n := by
        rw [hdec, List.length_append, List.length_cons] at hw
        omega
      have hmem : Sign.T ∉ c::r := fun h => hbin (hdec ▸ List.mem_append_right _ h)
      let v := p.map Sign.flip ++ c::r
      have hv : v = alt d.flip p.length ++ c::r := by
        calc
          v = (alt d p.length).map Sign.flip ++ c::r :=
            congrArg (fun q : List Sign => q.map Sign.flip ++ c::r) hpa
          _ = _ := by rw [alt_flip]
      have hvlen : v.length = n-1 := by
        rw [hdec] at hw
        simpa only [v, List.length_append, List.length_map] using hw
      have hvbin : Sign.T ∉ v := by
        rw [hv, List.mem_append, not_or]
        exact ⟨tie_not_mem_alt (compare_flip_ne_tie hd) _, hmem⟩
      have hvdef : defect v < defect (d::l) := by
        rw [hdec]
        have he := defect_flip_prefix (r := r) hp hc hpc
        change defect v + 1 = defect (p++c::r) at he
        omega
      suffices hcount : classSize n (d::l) ≤ classSize n v ∧
          (v = alt d.flip (n-1) → classSize n (d::l) < classSize n v) by
        exact ⟨v, hvlen, hvbin, hvdef, hcount.1, fun ht =>
          hcount.2 (hv.trans (alternating_target _ _ (by omega) hpos _ _ _ (hv ▸ ht)))⟩
      have hsrc : d::l = alt d p.length ++ c::r :=
        hdec.trans (congrArg (fun q : List Sign => q ++ c::r) hpa)
      by_cases he : Even (p.length+1)
      · have ho : Odd p.length := by
          simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
          omega
        have hcd : c = d := hpc.symm.trans
          ((congrArg (fun q : List Sign => q.getLastD .T) hpa).trans
            (last_alt_of_odd d ho))
        rw [hsrc,hv,hcd]
        simpa only [Nat.add_sub_cancel] using
          even (k := p.length+1) (r := r) (by omega) he hlt hd
      · have ho : Odd (p.length+1) := by
          simp only [Nat.even_iff, Nat.odd_iff] at he ⊢
          omega
        have he' : Even p.length := by
          simp only [Nat.even_iff, Nat.odd_iff] at ho ⊢
          omega
        have hcd : c = d.flip := hpc.symm.trans
          ((congrArg (fun q : List Sign => q.getLastD .T) hpa).trans
            (last_alt_of_even_pos d he' hpos))
        rw [hsrc,hv,hcd]
        simpa only [Nat.add_sub_cancel] using
          odd (k := p.length+1) (r := r) (by
            simp only [Nat.even_iff] at he'
            omega) ho hlt hd

/-- Repair the first repeated binary comparison, preserving the full target class. -/
theorem binary_repair {n : ℕ} (hn : 3 ≤ n) (w : List Sign)
    (hw : w.length = n-1) (hbin : Sign.T ∉ w) (ha : ¬ IsAlternating n w) :
    ∃ v : List Sign, v.length = n-1 ∧ .T ∉ v ∧ defect v < defect w ∧
      classSize n w ≤ classSize n v ∧
      (IsAlternating n v → classSize n w < classSize n v) :=
  binary_repair_of_parities (even_binary_repair hn) (odd_binary_repair hn)
    hn w hw hbin ha

/-- Every nonalternating binary comparison class is strictly dominated. -/
theorem binary_class_dominated {n : ℕ} (hn : 3 ≤ n) (w : List Sign)
    (hw : w.length = n-1) (hbin : Sign.T ∉ w) (ha : ¬ IsAlternating n w) :
    ∃ z : List Sign, IsAlternating n z ∧ classSize n w < classSize n z :=
  binary_dominated defect (binary_repair hn) w hw hbin ha

end ParkingFunctions
