import MathProblems.TernarySixPalindromes.ForbiddenData
import MathProblems.TernarySixPalindromes.Morphism

namespace TernarySixPalindromes

private def digit (z : BinaryWord) (i : Nat) : Bool := z[i]?.getD false

private def window (z : BinaryWord) (i n : Nat) : BinaryWord :=
  List.ofFn (fun (j : Fin n) => digit z (i + j.val))

private theorem window_eq (z : BinaryWord) {i n : Nat} (h : i + n ≤ z.length) :
    window z i n = (z.drop i).take n := by
  unfold window
  have hn : n ≤ (z.drop i).length := by simp; omega
  apply List.ext_getElem (by simp [List.length_take_of_le hn])
  intro j hj₁ hj₂
  simp only [List.length_ofFn] at hj₁
  simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, digit]
  rw [List.getElem?_eq_getElem (by omega : i + j < z.length)]
  rfl

private theorem window_not_forbidden {z : BinaryWord} (h : AvoidsForbidden z)
    {i n : Nat} (hi : i + n ≤ z.length) : window z i n ∉ forbiddenBinary := by
  intro hp
  exact h _ hp (window_eq z hi ▸ factor_slice i n z)

private theorem win3 (z : BinaryWord) (i : Nat) :
    window z i 3 = [digit z i, digit z (i+1), digit z (i+2)] := by
  simp [window, List.ofFn_succ]

private theorem win5 (z : BinaryWord) (i : Nat) :
    window z i 5 = [digit z i, digit z (i+1), digit z (i+2),
      digit z (i+3), digit z (i+4)] := by
  simp [window, List.ofFn_succ]

private theorem win7 (z : BinaryWord) (i : Nat) :
    window z i 7 = [digit z i, digit z (i+1), digit z (i+2), digit z (i+3),
      digit z (i+4), digit z (i+5), digit z (i+6)] := by
  simp [window, List.ofFn_succ]

private theorem triple_boolean : ∀ a b c : Bool, a = b → b = c →
    [a,b,c] ∈ forbiddenBinary := by decide

private theorem alternate_boolean : ∀ a b c d e : Bool,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → [a,b,c,d,e] ∈ forbiddenBinary := by decide

private theorem bridged_boolean : ∀ a b c d e f g : Bool,
    b = c → e = f → c ≠ d → d ≠ e →
    [a,b,c] ∉ forbiddenBinary → [e,f,g] ∉ forbiddenBinary →
    [a,b,c,d,e,f,g] ∈ forbiddenBinary := by
  intro a b c d e f g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

/-- A double at zero-based position `i`, with a letter on each side. -/
def InternalDouble (z : BinaryWord) (i : Nat) : Prop :=
  1 ≤ i ∧ i + 2 < z.length ∧ digit z i = digit z (i + 1)

private theorem adjacent_double_parity {z : BinaryWord} (h : AvoidsForbidden z)
    {i j : Nat} (hi : InternalDouble z i) (hj : InternalDouble z j) (hij : i < j)
    (hnone : ∀ k, i < k → k < j → ¬ InternalDouble z k) :
    i % 2 = j % 2 := by
  rcases hi with ⟨hip, hil, hd⟩
  rcases hj with ⟨hjp, hjl, he⟩
  have hdiff (k : Nat) (hik : i < k) (hkj : k < j) :
      digit z k ≠ digit z (k+1) :=
    fun heq => hnone k hik hkj ⟨by omega, by omega, heq⟩
  apply Classical.byContradiction
  intro hpar
  have hcases : j = i+1 ∨ j = i+3 ∨ i+5 ≤ j := by omega
  rcases hcases with h1 | h3 | h5
  · subst j
    have hw := window_not_forbidden h (i := i) (n := 3) (by omega)
    rw [win3] at hw
    exact hw (triple_boolean _ _ _ hd (by simpa [Nat.add_assoc] using he))
  · let k := i-1
    have hki : k+1 = i := by dsimp [k]; omega
    have hkj : k+4 = j := by omega
    have hl := window_not_forbidden h (i := k) (n := 3) (by omega)
    have hr := window_not_forbidden h (i := j) (n := 3) (by omega)
    have hw := window_not_forbidden h (i := k) (n := 7) (by omega)
    rw [win3] at hl hr
    rw [win7] at hw
    refine hw (bridged_boolean _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ hl ?_)
    · simpa only [show k+2 = i+1 by omega, hki] using hd
    · simpa only [show k+5 = j+1 by omega, hkj] using he
    · simpa only [show k+2 = i+1 by omega, show k+3 = (i+1)+1 by omega] using
        hdiff (i+1) (by omega) (by omega)
    · simpa only [show k+3 = i+2 by omega, show k+4 = (i+2)+1 by omega] using
        hdiff (i+2) (by omega) (by omega)
    · simpa only [show k+5 = j+1 by omega, show k+6 = j+2 by omega, hkj] using hr
  · have hw := window_not_forbidden h (i := i+1) (n := 5) (by omega)
    rw [win5] at hw
    refine hw (alternate_boolean _ _ _ _ _ ?_ ?_ ?_ ?_)
    · exact hdiff (i+1) (by omega) (by omega)
    · exact hdiff (i+2) (by omega) (by omega)
    · exact hdiff (i+3) (by omega) (by omega)
    · exact hdiff (i+4) (by omega) (by omega)

private theorem ordered_internal_double_parity {z : BinaryWord} (h : AvoidsForbidden z)
    {i j : Nat} (hi : InternalDouble z i) (hj : InternalDouble z j) (hij : i ≤ j) :
    i % 2 = j % 2 := by
  by_cases heq : i = j
  · subst j
    rfl
  have hlt : i < j := by omega
  by_cases hmid : ∃ k, i < k ∧ k < j ∧ InternalDouble z k
  · obtain ⟨k, hik, hkj, hk⟩ := hmid
    exact (ordered_internal_double_parity h hi hk (by omega)).trans
      (ordered_internal_double_parity h hk hj (by omega))
  · exact adjacent_double_parity h hi hj hlt (fun k hik hkj hk => hmid ⟨k,hik,hkj,hk⟩)
termination_by j-i
decreasing_by all_goals omega

/-- The starting positions of every two internal doubles have the same parity. -/
theorem internal_double_parity {z : BinaryWord} (h : AvoidsForbidden z)
    {i j : Nat} (hi : InternalDouble z i) (hj : InternalDouble z j) :
    i % 2 = j % 2 := by
  by_cases hij : i ≤ j
  · exact ordered_internal_double_parity h hi hj hij
  · exact (ordered_internal_double_parity h hj hi (by omega)).symm

private theorem aligns {z : BinaryWord} (h : AvoidsForbidden z) :
    ∃ a : Nat, 1 ≤ a ∧ a ≤ 2 ∧ ∀ i, a % 2 = i % 2 → ¬ InternalDouble z i := by
  by_cases hh : ∃ i, InternalDouble z i
  · obtain ⟨j,hj⟩ := hh
    let a := if j % 2 = 0 then 1 else 2
    have hpar : a % 2 ≠ j % 2 := by dsimp [a]; split <;> omega
    refine ⟨a, by dsimp [a]; split <;> omega, by dsimp [a]; split <;> omega, ?_⟩
    intro i hai hi
    apply hpar
    rw [hai]
    exact internal_double_parity h hi hj
  · exact ⟨1, by decide, by decide, fun i _ hi => hh ⟨i,hi⟩⟩

private theorem decode_middle (m : BinaryWord) :
    m.length % 2 = 0 →
    (∀ i : Nat, i % 2 = 0 → i+1 < m.length → digit m i ≠ digit m (i+1)) →
    ∃ z : BinaryWord, m = tm z := by
  cases m with
  | nil => exact fun _ _ => ⟨[], rfl⟩
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b t =>
      intro hev hd
      have hne : a ≠ b := hd 0 (by decide) (by simp)
      have hb : b = !a := by cases a <;> cases b <;> simp_all
      have ht : t.length % 2 = 0 := by simp only [List.length_cons] at hev; omega
      have hsmall (i : Nat) (hie : i % 2 = 0) (hil : i+1 < t.length) :
          digit t i ≠ digit t (i+1) := by
        exact hd (i+2) (by omega) (by simp only [List.length_cons]; omega)
      obtain ⟨z,hz⟩ := decode_middle t ht hsmall
      exact ⟨a::z, by simp [tm, hb, hz]⟩
termination_by m.length
decreasing_by simp only [List.length_cons]; omega

/-- A word avoiding the six patterns has a Thue–Morse middle after removing
at most two letters at either end. No lower bound on the length is needed. -/
theorem exists_tm_cut (z : BinaryWord) (h : AvoidsForbidden z) :
    ∃ p z' q : BinaryWord, z = p ++ tm z' ++ q ∧ p.length ≤ 2 ∧ q.length ≤ 2 := by
  by_cases hs : z.length ≤ 2
  · exact ⟨z, [], [], by simp [tm], hs, by simp⟩
  obtain ⟨a, ha₁, ha₂, hpar⟩ := aligns h
  let n := (z.length - a - 1) - (z.length - a - 1) % 2
  have hn : n % 2 = 0 := by dsimp [n]; omega
  have hfit : a + n < z.length := by dsimp [n]; omega
  have hend : z.length - (a+n) ≤ 2 := by dsimp [n]; omega
  let m := (z.drop a).take n
  have hml : m.length = n := List.length_take_of_le (by simp; omega)
  have hdigit (i : Nat) (hi : i < n) :
      digit m i = digit z (a+i) := by
    simp only [digit, m, List.getElem?_take_of_lt hi, List.getElem?_drop]
  obtain ⟨z',hz'⟩ := decode_middle m (by simpa only [hml] using hn) (by
    intro i hie hil he
    rw [hml] at hil
    rw [hdigit i (by omega), hdigit (i+1) hil] at he
    exact hpar (a+i) (by omega) ⟨by omega, by omega, by simpa [Nat.add_assoc] using he⟩)
  refine ⟨z.take a, z', (z.drop a).drop n, ?_, Nat.le_trans (List.length_take_le _ _) ha₂, ?_⟩
  · rw [← hz']
    change z = z.take a ++ (z.drop a).take n ++ (z.drop a).drop n
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simpa [List.length_drop] using hend

end TernarySixPalindromes
