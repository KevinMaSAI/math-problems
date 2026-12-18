import MathProblems.CantorPalindrome.Automaton

namespace CantorPalindrome

def inclusionCheck (A B : List State) : Bool := A.all fun p => B.contains p

theorem inclusionCheck_sound {A B : List State} (h : inclusionCheck A B = true) :
    ∀ p ∈ A, p ∈ B :=
  fun p hp => List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)

def digitList : List Digit := [0, 1, 2]

theorem mem_digitList (u : Digit) : u ∈ digitList := by
  rcases digit_cases u with rfl | rfl | rfl <;> decide

/-- Check nonemptiness, suffix lengths, and all three next-set inclusions. -/
def rowCheck (n : ℕ) (bank : ℕ → List State) (edge : ℕ → Digit → ℕ)
    (i : ℕ) : Bool :=
  (!(bank i).isEmpty && (bank i).all (fun p => decide (p.2.length ≤ 5))) &&
  digitList.all fun u =>
    let j := edge i u
    decide (j < n) && inclusionCheck (bank j) ((bank i).flatMap (next 4 u))

/-- A contiguous range of independent row checks. Can be split into proof chunks. -/
def rangeCheck (f : ℕ → Bool) (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => f s && rangeCheck f (s + 1) n

theorem rangeCheck_append {f : ℕ → Bool} {s a b : ℕ}
    (ha : rangeCheck f s a = true) (hb : rangeCheck f (s + a) b = true) :
    rangeCheck f s (a + b) = true := by
  induction a generalizing s with
  | zero => simpa using hb
  | succ a ih =>
    have hx := Bool.and_eq_true_iff.mp ha
    have htail := ih hx.2 (by
      rw [show s + 1 + a = s + (a + 1) by omega]
      exact hb)
    rw [show a + 1 + b = a + b + 1 by omega, rangeCheck, hx.1, htail]
    rfl

theorem rangeCheck_sound {f : ℕ → Bool} {s n i : ℕ}
    (h : rangeCheck f s n = true) (hsi : s ≤ i) (hin : i < s + n) :
    f i = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have hx := Bool.and_eq_true_iff.mp h
    by_cases heq : i = s
    · simpa only [heq] using hx.1
    · exact ih hx.2 (by omega) (by omega)

theorem nextSet_mono {A B : List State} {k : ℕ} {u : Digit}
    (h : ∀ p ∈ A, p ∈ B) :
    ∀ q ∈ A.flatMap (next k u), q ∈ B.flatMap (next k u) := by
  intro q hq
  obtain ⟨p, hp, hn⟩ := List.mem_flatMap.mp hq
  exact List.mem_flatMap.mpr ⟨p, h p hp, hn⟩

theorem rowCheck_sound {n i : ℕ} {bank : ℕ → List State} {edge : ℕ → Digit → ℕ}
    (h : rowCheck n bank edge i = true) :
    (∃ p, p ∈ bank i) ∧
      (∀ p ∈ bank i, p.2.length ≤ 5) ∧
      (∀ u, edge i u < n ∧
        ∀ q ∈ bank (edge i u), q ∈ (bank i).flatMap (next 4 u)) := by
  unfold rowCheck at h
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, hw⟩ := Bool.and_eq_true_iff.mp hl
  refine ⟨?_, ?_, ?_⟩
  · cases hh : bank i with
    | nil => simp [hh] at hn
    | cons p ps => exact ⟨p, by simp⟩
  · intro p hp
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hw p hp)
  · intro u
    obtain ⟨hj, hsub⟩ := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hr u (mem_digitList u))
    exact ⟨decide_eq_true_eq.mp hj, inclusionCheck_sound hsub⟩

/-- A checked family of nonempty under-approximations guarantees a surviving run. -/
theorem run_nonempty_of_certificate {n : ℕ} {bank : ℕ → List State}
    {edge : ℕ → Digit → ℕ} (h : rangeCheck (rowCheck n bank edge) 0 n = true)
    (us : List Digit) (states : List State)
    (hinit : ∃ i < n, ∀ p ∈ bank i, p ∈ states) :
    ∃ p, p ∈ run 4 states us := by
  induction us generalizing states with
  | nil =>
    obtain ⟨i, hi, hs⟩ := hinit
    have hr := rowCheck_sound (rangeCheck_sound h (Nat.zero_le i) (by simpa using hi))
    obtain ⟨p, hp⟩ := hr.1
    exact ⟨p, hs p hp⟩
  | cons u us ih =>
    obtain ⟨i, hi, hs⟩ := hinit
    have hr := rowCheck_sound (rangeCheck_sound h (Nat.zero_le i) (by simpa using hi))
    exact ih _ ⟨edge i u, (hr.2.2 u).1, fun q hq =>
      nextSet_mono hs q ((hr.2.2 u).2 q hq)⟩

end CantorPalindrome
