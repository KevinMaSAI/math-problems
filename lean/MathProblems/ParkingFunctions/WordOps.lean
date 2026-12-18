import MathProblems.ParkingFunctions.Basic
import Mathlib.Algebra.Ring.Parity

namespace ParkingFunctions

@[simp] theorem length_encode (l : List ℕ) : (encode l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [encode_cons_cons, List.length_cons, ih]
      omega

@[simp] theorem length_alt (d : Sign) (m : ℕ) : (alt d m).length = m := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => simp [alt, ih]

theorem encode_append (l r : List ℕ) (hl : l ≠ []) (hr : r ≠ []) :
    encode (l ++ r) =
      encode l ++ [compareSign (l.getLastD 0) (r.headD 0)] ++ encode r := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => exact (hr rfl).elim
      | cons b r => simp [List.getLastD_eq_getLast?]
    | cons b l =>
      rw [List.cons_append, List.cons_append, encode_cons_cons]
      have hi := ih (by simp)
      simp only [List.cons_append] at hi
      rw [hi]
      simp only [encode_cons_cons, List.cons_append, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons]

theorem encode_reverse (l : List ℕ) :
    encode l.reverse = (encode l).reverse.map Sign.flip := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, encode_append _ _ (by simp) (by simp), ih]
      simp only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.getLast?_concat,
        Option.getD_some, List.headD_cons, encode_singleton, List.append_nil,
        encode_cons_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [compareSign_swap a b]

theorem alt_flip (d : Sign) (m : ℕ) : (alt d m).map Sign.flip = alt d.flip m := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => simp only [alt, List.map_cons, ih]

theorem alt_append (d : Sign) (m n : ℕ) :
    alt d (m+n) = alt d m ++ alt (if Even m then d else d.flip) n := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    cases Classical.em (Even m) with
    | inl h =>
      have h' : ¬ Even (m+1) := by simp only [Nat.even_iff] at h ⊢; omega
      rw [show m+1+n=m+n+1 by omega, alt, alt, ih]
      simp only [if_pos h, if_neg h', List.cons_append]
    | inr h =>
      have h' : Even (m+1) := by simp only [Nat.even_iff] at h ⊢; omega
      rw [show m+1+n=m+n+1 by omega, alt, alt, ih]
      simp only [if_neg h, if_pos h', Sign.flip_flip, List.cons_append]

theorem alt_append_even (d : Sign) (m n : ℕ) (h : Even m) :
    alt d (m+n) = alt d m ++ alt d n := by simp only [alt_append, if_pos h]

theorem alt_append_odd (d : Sign) (m n : ℕ) (h : Odd m) :
    alt d (m+n) = alt d m ++ alt d.flip n := by
  rw [alt_append, if_neg]
  simp only [Nat.even_iff, Nat.odd_iff] at h ⊢
  omega

theorem alt_snoc_even (d : Sign) (m : ℕ) (h : Even m) :
    alt d (m+1) = alt d m ++ [d] := by
  rw [alt_append_even d m 1 h]
  rfl

theorem alt_snoc_odd (d : Sign) (m : ℕ) (h : Odd m) :
    alt d (m+1) = alt d m ++ [d.flip] := by
  rw [alt_append_odd d m 1 h]
  rfl

theorem alt_reverse (d : Sign) (m : ℕ) :
    (alt d m).reverse = alt (if Even m then d.flip else d) m := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rw [alt, List.reverse_cons, ih]
    by_cases h : Even m
    · have h' : ¬ Even (m+1) := by
        simp only [Nat.even_iff] at h ⊢
        omega
      rw [if_pos h, if_neg h', Sign.flip_flip, alt_snoc_even d m h]
    · have ho : Odd m := by
        simp only [Nat.odd_iff, Nat.even_iff] at h ⊢
        omega
      have h' : Even (m+1) := by
        simp only [Nat.even_iff] at h ⊢
        omega
      rw [if_neg h, if_pos h', alt_snoc_odd d.flip m ho, Sign.flip_flip]

theorem alt_reverse_odd (d : Sign) {m : ℕ} (hm : Odd m) :
    (alt d m).reverse = alt d m := by
  rw [alt_reverse, if_neg]
  simp only [Nat.even_iff, Nat.odd_iff] at hm ⊢
  omega

theorem alt_reverse_even (d : Sign) {m : ℕ} (hm : Even m) :
    (alt d m).reverse = alt d.flip m := by
  rw [alt_reverse, if_pos hm]


theorem compare_flip_ne_tie {d : Sign} (h : d ≠ .T) : d.flip ≠ .T := by
  cases d <;> simp_all

theorem flip_ne_self_of_ne_tie {d : Sign} (h : d ≠ .T) : d.flip ≠ d := by
  cases d <;> simp_all

theorem flip_injective : Function.Injective Sign.flip := by
  intro x y h
  simpa only [Sign.flip_flip] using congrArg Sign.flip h

theorem tie_not_mem_alt {d : Sign} (hd : d ≠ .T) (m : ℕ) : Sign.T ∉ alt d m := by
  induction m generalizing d with
  | zero => simp
  | succ m ih => simp only [alt, List.mem_cons, not_or]
                 exact ⟨Ne.symm hd, ih (compare_flip_ne_tie hd)⟩

theorem tie_not_mem_flip {w : List Sign} (h : Sign.T ∉ w) : Sign.T ∉ w.map Sign.flip := by
  intro hx
  obtain ⟨s, hm, he⟩ := List.mem_map.mp hx
  have hfix : Sign.T.flip = .T := rfl
  exact h (by rwa [flip_injective (he.trans hfix.symm)] at hm)

theorem encode_split {a : List ℕ} {p r : List Sign} {c : Sign}
    (h : encode a = p ++ c::r) :
    ∃ l v : List ℕ, l ≠ [] ∧ v ≠ [] ∧ a = l++v ∧ encode l=p ∧
      compareSign (l.getLastD 0) (v.headD 0)=c ∧ encode v=r := by
  induction p generalizing a with
  | nil =>
    rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
    · simp at h
    · simp at h
    simp only [encode_cons_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[x], y::a, by simp, by simp, rfl, rfl, h.1, h.2⟩
  | cons d p ih =>
    rcases a with _ | ⟨x, _ | ⟨y, a⟩⟩
    · simp at h
    · simp at h
    simp only [encode_cons_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨l, v, hl, hv, ha, hp, hc, hr⟩ := ih h.2
    have he : l.headD 0 = y := by
      cases l with
      | nil => contradiction
      | cons b l => simpa using congrArg (fun l : List ℕ => l.headD 0) ha.symm
    refine ⟨x::l,v,by simp,hv,by rw [ha, List.cons_append],?_,?_,hr⟩
    · cases l with
      | nil => contradiction
      | cons b l =>
        rw [encode_cons_cons, hp]
        have hb : b = y := he
        simpa only [hb, h.1]
    · cases l with
      | nil => contradiction
      | cons b l =>
        simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hc

/-- A binary word either follows its initial alternating direction throughout,
or its first repeated sign follows a nonempty alternating prefix. -/
theorem cons_alt_or_first_defect (d : Sign) (l : List Sign)
    (h : Sign.T ∉ d::l) :
    d::l = alt d (l.length+1) ∨
      ∃ p c r, p ≠ [] ∧ p = alt d p.length ∧ p.getLastD .T = c ∧
        c ≠ .T ∧ d::l = p ++ c::r := by
  induction l generalizing d with
  | nil => exact Or.inl rfl
  | cons e l ih =>
    have hd : d ≠ .T := fun he => h (by rw [he]; simp)
    have he : e ≠ .T := fun he => h (by rw [he]; simp)
    by_cases hh : e = d.flip
    · rcases ih e (fun ht => h (List.mem_cons_of_mem _ ht)) with ha | ⟨p,c,r,hp,hpa,hpc,hc,hl⟩
      · left
        simp only [List.length_cons]
        rw [alt]
        rw [← hh, ← ha]
      · right
        refine ⟨d::p,c,r,by simp,?_,?_,hc,by rw [List.cons_append,← hl]⟩
        · simp only [List.length_cons, alt, ← hh, List.cons.injEq, true_and]
          exact hpa
        · cases p with
          | nil => contradiction
          | cons b p =>
            simpa only [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hpc
    · have heq : d = e := by
        cases d <;> cases e <;> simp_all
      subst e
      exact Or.inr ⟨[d],d,l,by simp,by simp,rfl,hd,rfl⟩

/-- Number of occurrences of repeated adjacent comparison signs. -/
def defect : List Sign → ℕ
  | d::e::l => (if d = e then 1 else 0) + defect (e::l)
  | _ => 0

@[simp] theorem defect_nil : defect []=0 := rfl
@[simp] theorem defect_singleton (d : Sign) : defect [d]=0 := rfl
@[simp] theorem defect_cons_cons (d e : Sign) (l : List Sign) :
    defect (d::e::l)=(if d=e then 1 else 0)+defect (e::l) := rfl

theorem defect_flip (l : List Sign) : defect (l.map Sign.flip) = defect l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases l with
    | nil => rfl
    | cons e l =>
      have heq : d.flip = e.flip ↔ d = e :=
        ⟨fun h => flip_injective h, congrArg Sign.flip⟩
      simp only [List.map_cons, defect_cons_cons, heq] at ih ⊢
      rw [ih]

theorem defect_append_cons (p : List Sign) (c : Sign) (r : List Sign) (hp : p ≠ []) :
    defect (p++c::r) = defect p + (if p.getLastD .T = c then 1 else 0) + defect (c::r) := by
  induction p with
  | nil => contradiction
  | cons d p ih =>
    cases p with
    | nil => simp [List.getLastD_eq_getLast?]
    | cons e p =>
      have hi := ih (by simp)
      simp only [List.cons_append] at hi
      simp only [List.cons_append, defect_cons_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons] at hi ⊢
      omega

theorem defect_flip_prefix {p r : List Sign} {c : Sign}
    (hp : p ≠ []) (hc : c ≠ .T) (hpc : p.getLastD .T = c) :
    defect (p.map Sign.flip ++ c::r) + 1 = defect (p ++ c::r) := by
  have hpm : p.map Sign.flip ≠ [] := by simpa
  have hlast : (p.map Sign.flip).getLastD .T = c.flip := by
    have hf : Sign.T.flip = .T := rfl
    rw [← hf, List.getLastD_map, hpc]
  rw [defect_append_cons _ _ _ hp, defect_append_cons _ _ _ hpm, defect_flip, hlast, hpc]
  simp only [flip_ne_self_of_ne_tie hc, if_false, if_true]
  omega

theorem defect_alt {d : Sign} (h : d ≠ .T) (m : ℕ) : defect (alt d m) = 0 := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      change defect (d :: d.flip :: alt d.flip.flip m) = 0
      rw [defect_cons_cons, if_neg (Ne.symm (flip_ne_self_of_ne_tie h)), Nat.zero_add]
      exact ih (compare_flip_ne_tie h)

theorem defect_zero_iff_alternating (w : List Sign) (hb : Sign.T ∉ w) :
    defect w = 0 ↔ ∃ d : Sign, d ≠ .T ∧ w = alt d w.length := by
  constructor
  · intro h
    cases w with
    | nil => exact ⟨.A, by decide, rfl⟩
    | cons d w =>
      have hd : d ≠ .T := fun he => hb (by rw [he]; simp)
      rcases cons_alt_or_first_defect d w hb with ha | ⟨p,c,r,hp,_,hc,hct,hdec⟩
      · exact ⟨d,hd,ha⟩
      · rw [hdec] at h
        have he := defect_flip_prefix (r := r) hp hct hc
        omega
  · rintro ⟨d,hd,h⟩
    exact (congrArg defect h).trans (defect_alt hd _)

end ParkingFunctions
