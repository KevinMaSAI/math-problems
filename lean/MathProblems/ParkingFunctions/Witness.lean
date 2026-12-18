import MathProblems.ParkingFunctions.Closure
import Mathlib.Data.List.Perm.Subperm

namespace ParkingFunctions

/-- Positions occupied by peaks in an alternating word. Indexing starts at zero. -/
def isHigh (d : Sign) (i : ℕ) : Bool :=
  match d with
  | .A => decide (i % 2 = 1)
  | .D => decide (i % 2 = 0)
  | .T => false

private theorem high_flip (d : Sign) (i : ℕ) (hd : d ≠ .T) :
    isHigh d (i + 1) = isHigh d.flip i := by
  cases d <;> simp [isHigh] at * <;> omega

private theorem high_next (d : Sign) (i : ℕ) (hd : d ≠ .T) :
    isHigh d (i + 1) = !(isHigh d i) := by
  rcases d with _ | _ | _
  · by_cases h : i % 2 = 1
    · simp [isHigh, h, show (i + 1) % 2 ≠ 1 by omega]
    · simp [isHigh, h, show (i + 1) % 2 = 1 by omega]
  · by_cases h : i % 2 = 0
    · simp [isHigh, h, show (i + 1) % 2 ≠ 0 by omega]
    · simp [isHigh, h, show (i + 1) % 2 = 0 by omega]
  · exact (hd rfl).elim

/-- The low entries are 1, the high entries 2, and one optional high entry is n. -/
def altWitness (d : Sign) (n : ℕ) (spike : Option ℕ := none) : List ℕ :=
  List.ofFn fun i : Fin n =>
    if isHigh d i then (if spike = some i.val then n else 2) else 1

@[simp] theorem length_altWitness (d : Sign) (n : ℕ) (spike : Option ℕ) :
    (altWitness d n spike).length = n := by
  simp [altWitness]

theorem getElem_altWitness (d : Sign) (n : ℕ) (spike : Option ℕ)
    (i : ℕ) (hi : i < (altWitness d n spike).length) :
    (altWitness d n spike)[i] =
      (if isHigh d i then (if spike = some i then n else 2) else 1) := by
  simp [altWitness]

private theorem encode_length (l : List ℕ) : (encode l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simp only [encode_cons_cons, List.length_cons] at *
      omega

private theorem alt_length (d : Sign) (m : ℕ) : (alt d m).length = m := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => simp [ih]

private theorem encode_get (l : List ℕ) (i : ℕ) (hi : i < (encode l).length) :
    (encode l)[i] =
      compareSign (l[i]'(by rw [encode_length] at hi; omega))
        (l[i+1]'(by rw [encode_length] at hi; omega)) := by
  induction l generalizing i with
  | nil => simp [encode] at hi
  | cons x l ih =>
    cases l with
    | nil => simp at hi
    | cons y l =>
      cases i with
      | zero => rfl
      | succ i =>
        simpa only [encode_cons_cons, List.getElem_cons_succ] using
          ih i (by simpa only [encode_cons_cons, List.length_cons, Nat.succ_lt_succ_iff] using hi)

private theorem alt_get (d : Sign) (m : ℕ) (hd : d ≠ .T)
    (i : ℕ) (hi : i < (alt d m).length) :
    (alt d m)[i] = if isHigh d i then .D else .A := by
  induction m generalizing d i with
  | zero => simp at hi
  | succ m ih =>
    cases i with
    | zero => cases d <;> simp_all [isHigh]
    | succ i =>
      have hflip : d.flip ≠ .T := by cases d <;> simp_all
      simpa only [alt, List.getElem_cons_succ, high_flip d i hd] using
        ih d.flip hflip i (by simpa only [alt, List.length_cons, Nat.succ_lt_succ_iff] using hi)

private theorem encode_of_high {d : Sign} (hd : d ≠ .T) (a : List ℕ)
    (h : ∀ (i : ℕ) (hi : i + 1 < a.length),
      if isHigh d i then a[i+1] < a[i]'(by omega) else a[i]'(by omega) < a[i+1]) :
    encode a = alt d (a.length - 1) := by
  apply List.ext_getElem
  · rw [alt_length, encode_length]
  · intro i hi hi'
    have hi1 : i+1 < a.length := by rw [encode_length] at hi; omega
    rw [encode_get, alt_get d _ hd]
    specialize h i hi1
    cases hb : isHigh d i <;> simp_all

theorem encode_altWitness {d : Sign} {n : ℕ} (hd : d ≠ .T) (hn : 3 ≤ n)
    (spike : Option ℕ) : encode (altWitness d n spike) = alt d (n-1) := by
  have h := encode_of_high hd (altWitness d n spike) ?_
  · simpa using h
  · intro i hi
    rw [getElem_altWitness, getElem_altWitness, high_next d i hd]
    cases isHigh d i <;> simp <;> split <;> omega

theorem altWitness_low {d : Sign} {n i : ℕ} {spike : Option ℕ}
    (hi : i < (altWitness d n spike).length) (h : isHigh d i = false) :
    (altWitness d n spike)[i] = 1 := by
  simp [getElem_altWitness, h]

theorem altWitness_high {d : Sign} {n i : ℕ} {spike : Option ℕ}
    (hi : i < (altWitness d n spike).length) (h : isHigh d i = true) :
    (altWitness d n spike)[i] = if spike = some i then n else 2 := by
  simp [getElem_altWitness, h]

/-- Spiking just after an ascent makes that ascent have the largest possible gap. -/
theorem altWitness_ascent_spike {d : Sign} {n : ℕ} {p r : List Sign}
    (hd : d ≠ .T) (hw : alt d (n-1) = p ++ .A :: r) :
    let b := altWitness d n (some (p.length+1))
    ∀ (hi : p.length < b.length) (hj : p.length+1 < b.length),
      b[p.length] = 1 ∧ b[p.length+1] = n := by
  intro b hi hj
  have hs : p.length < (alt d (n-1)).length := by simp [hw]
  have ha := List.getElem_of_append hw (i := p.length) rfl
  rw [alt_get d _ hd _ hs] at ha
  have hlo : isHigh d p.length = false := by
    cases h : isHigh d p.length <;> simp_all
  have hhi : isHigh d (p.length+1) = true := by simp [high_next d _ hd, hlo]
  exact ⟨altWitness_low hi hlo, by simpa using altWitness_high (spike := some (p.length+1)) hj hhi⟩

private theorem count_le_one_of_single_index (x : ℕ) (l : List ℕ)
    (h : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      l[i] = x → l[j] = x → i = j) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases hy : y = x
    · subst y
      have hn : x ∉ l := by
        intro hm
        obtain ⟨i, hi, hei⟩ := List.getElem_of_mem hm
        have hh := h 0 (i+1) (by simp) (by simp [hi]) rfl (by simpa using hei)
        omega
      simp [List.count_eq_zero_of_not_mem hn]
    · simpa [List.count_cons, hy] using ih (fun i j hi hj xi xj => by
        have hh := h (i+1) (j+1) (by simp [hi]) (by simp [hj])
          (by simpa using xi) (by simpa using xj)
        omega)

theorem parking_altWitness {d : Sign} {n : ℕ} (hd : d ≠ .T) (hn : 3 ≤ n)
    (spike : Option ℕ) : IsParking (altWitness d n spike) := by
  apply parking_of_ones_twos_max
  · simpa
  · have low : ∃ i < n, isHigh d i = false := by
      cases d
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact (hd rfl).elim
    obtain ⟨i, hi, hlow⟩ := low
    exact List.mem_iff_getElem.mpr ⟨i, by simpa, altWitness_low (by simpa) hlow⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hx
    simp only [getElem_altWitness, length_altWitness]
    split <;> (try split) <;> simp
  · rw [length_altWitness]
    apply count_le_one_of_single_index
    intro i j hi hj hx hy
    rw [getElem_altWitness] at hx hy
    have f (k : ℕ)
        (h : (if isHigh d k then (if spike = some k then n else 2) else 1) = n) :
        spike = some k := by
      split at h
      · split at h
        · assumption
        · omega
      · omega
    exact Option.some.inj ((f i hx).symm.trans (f j hy))

/-- A distinct-valued realization, assigning small values to valleys and large values to peaks. -/
def altPermutation (d : Sign) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => if isHigh d i then n - i.val / 2 else i.val / 2 + 1

@[simp] theorem length_altPermutation (d : Sign) (n : ℕ) :
    (altPermutation d n).length = n := by simp [altPermutation]

private theorem getElem_altPermutation (d : Sign) (n : ℕ) (i : ℕ)
    (hi : i < (altPermutation d n).length) :
    (altPermutation d n)[i] = if isHigh d i then n - i / 2 else i / 2 + 1 := by
  simp [altPermutation]

theorem encode_altPermutation {d : Sign} {n : ℕ} (hd : d ≠ .T) :
    encode (altPermutation d n) = alt d (n-1) := by
  have h := encode_of_high hd (altPermutation d n) ?_
  · simpa using h
  · intro i hi
    rw [getElem_altPermutation, getElem_altPermutation, high_next d i hd]
    simp only [length_altPermutation] at hi
    cases isHigh d i <;> simp <;> omega

theorem nodup_altPermutation {d : Sign} {n : ℕ} (hd : d ≠ .T) :
    (altPermutation d n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj h
  simp only [length_altPermutation] at hi hj
  rw [getElem_altPermutation, getElem_altPermutation] at h
  cases d
  · by_cases hi' : i % 2 = 1 <;> by_cases hj' : j % 2 = 1 <;>
      simp [isHigh, hi', hj'] at h <;> omega
  · by_cases hi' : i % 2 = 0 <;> by_cases hj' : j % 2 = 0 <;>
      simp [isHigh, hi', hj'] at h <;> omega
  · exact (hd rfl).elim

theorem perm_altPermutation {d : Sign} {n : ℕ} (hd : d ≠ .T) :
    (altPermutation d n).Perm ((List.range n).map Nat.succ) := by
  apply List.Subperm.perm_of_length_le (List.subperm_of_subset (nodup_altPermutation hd) ?_)
  · simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [length_altPermutation] at hi
    rw [getElem_altPermutation]
    apply List.mem_map.mpr
    split
    · exact ⟨n - i/2 - 1, List.mem_range.mpr (by omega), by omega⟩
    · exact ⟨i/2, List.mem_range.mpr (by omega), rfl⟩

theorem exists_alternating_permutation {d : Sign} (hd : d ≠ .T) (n : ℕ) :
    ∃ a : List ℕ, a.length = n ∧ a.Nodup ∧ IsParking a ∧ encode a = alt d (n-1) :=
  ⟨altPermutation d n, length_altPermutation _ _, nodup_altPermutation hd,
    parking_of_perm_range (by simpa using perm_altPermutation (n := n) hd),
    encode_altPermutation hd⟩

private theorem headD_eq_zero_get (l : List ℕ) (h : 0 < l.length) :
    l.headD 0 = l[0] := by
  simp [List.head?_eq_getElem?, List.getElem?_eq_getElem h]

private theorem lastD_eq_final_get (l : List ℕ) (h : 0 < l.length) :
    l.getLastD 0 = l[l.length-1]'(by omega) := by
  simp [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show l.length-1 < l.length by omega)]

theorem altWitness_head {d : Sign} {n : ℕ} {spike : Option ℕ} (hn : 0 < n) :
    (altWitness d n spike).headD 0 = if isHigh d 0 then
      (if spike = some 0 then n else 2) else 1 := by
  rw [headD_eq_zero_get _ (by simpa), getElem_altWitness]

/-- The selected peak is penultimate in this odd-length prefix; the endpoints are equal valleys. -/
theorem take_altWitness_A_odd {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (ho : k % 2 = 1) :
    let b := (altWitness .A n (some (k-2))).take k
    b.headD 0 = 1 ∧ b.getLastD 0 = 1 ∧ b.dropLast.getLastD 0 = n := by
  intro b
  have hlen : b.length = k := by simp [b, Nat.min_eq_left hkn]
  have hdrop : b.dropLast.length = k - 1 := by simp [hlen]
  refine ⟨?_, ?_, ?_⟩
  · rw [headD_eq_zero_get _ (by omega)]
    simp [b, getElem_altWitness, isHigh]
  · rw [lastD_eq_final_get _ (by omega)]
    simp [b, getElem_altWitness, isHigh, hlen, show (k - 1) % 2 ≠ 1 by omega]
  · rw [lastD_eq_final_get _ (by omega), List.getElem_dropLast]
    simp [b, getElem_altWitness, isHigh, hdrop, show k-1-1 = k-2 by omega,
      show (k-2)%2=1 by omega]

/-- In the unmodified descending-start witness an odd-length prefix has equal peak endpoints. -/
theorem take_altWitness_D_odd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (ho : k % 2 = 1) :
    let b := (altWitness .D n none).take k
    b.headD 0 = b.getLastD 0 := by
  intro b
  have hlen : b.length = k := by simp [b, Nat.min_eq_left hkn]
  rw [headD_eq_zero_get _ (by omega), lastD_eq_final_get _ (by omega)]
  simp [b, getElem_altWitness, isHigh, hlen, show (k-1)%2=0 by omega]

end ParkingFunctions
