import MathProblems.CantorUniformTranslation.Checker
import MathProblems.CantorUniformTranslation.Period

/-! A certificate gives successive carry sets as four-bit masks.
Every row is checked against the actual transition, not a trusted table. -/

namespace CantorUniformTranslation

open CantorPalindrome

/-- Use the canonical ordering of all four states in the executable checker. -/
def statesOfMask (m : ℕ) : List CarryPair :=
  allCarries.filter fun p => m.testBit (2 * p.1.val + p.2.val)

/-- Verify all exact transitions in a proposed list of successive carry sets. -/
def checkTrace (u : TernaryWord) (s L : ℕ) (accept : List CarryPair → Bool)
    (j : ℕ) (before : List CarryPair) : List ℕ → Bool
  | [] => !accept before
  | m :: ms =>
    let after := statesOfMask m
    decide (step (u (s+j)) (u (s+(L-1-j))) before = after) &&
      checkTrace u s L accept (j+1) after ms

theorem checkTrace_rejects {u : TernaryWord} {s L : ℕ}
    {accept : List CarryPair → Bool} {j : ℕ} {before : List CarryPair} {ms : List ℕ}
    (hbefore : before = inward u s L j)
    (hcheck : checkTrace u s L accept j before ms = true) :
    accept (inward u s L (j + ms.length)) = false := by
  induction ms generalizing j before with
  | nil =>
      simpa only [checkTrace, Bool.not_eq_true', hbefore, List.length_nil, Nat.add_zero] using hcheck
  | cons m ms ih =>
      simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hafter : statesOfMask m = inward u s L (j+1) := by
        simpa only [inward, hbefore] using hcheck.1.symm
      have h := ih hafter hcheck.2
      simpa only [List.length_cons, Nat.add_right_comm, Nat.add_assoc] using h

def checkEvenTrace (r h : ℕ) (ms : List ℕ) : Bool :=
  decide (ms.length = h) &&
    checkTrace periodicWord r (2*h) (fun st => st.any fun p => decide (p.1 = p.2))
      0 allCarries ms

def checkOddTrace (r h : ℕ) (ms : List ℕ) : Bool :=
  decide (ms.length = h) &&
    checkTrace periodicWord r (2*h+1)
      (fun st => st.any fun p =>
        ([0,1,2] : List Digit).any fun d => columnPossible (periodicWord (r+h)) d p.1 p.2)
      0 allCarries ms

theorem evenAccept_rejects_of_trace {r h : ℕ} {ms : List ℕ}
    (hcheck : checkEvenTrace r h ms = true) : evenAccept periodicWord r h = false := by
  unfold checkEvenTrace at hcheck
  obtain ⟨hlen, htrace⟩ := Bool.and_eq_true_iff.mp hcheck
  have hlen' := decide_eq_true_eq.mp hlen
  have h := checkTrace_rejects rfl htrace
  simpa only [Nat.zero_add, hlen', evenAccept] using h

theorem oddAccept_rejects_of_trace {r h : ℕ} {ms : List ℕ}
    (hcheck : checkOddTrace r h ms = true) : oddAccept periodicWord r h = false := by
  unfold checkOddTrace at hcheck
  obtain ⟨hlen, htrace⟩ := Bool.and_eq_true_iff.mp hcheck
  have hlen' := decide_eq_true_eq.mp hlen
  have hh := checkTrace_rejects rfl htrace
  rw [Nat.zero_add, hlen'] at hh
  exact hh

/-- Check both lengths at every index in a contiguous range of phases. -/
def checkPhaseRange (start count : ℕ) (evenRows oddRows : ℕ → List ℕ) : Bool :=
  (List.range count).all fun i =>
    checkEvenTrace (start+i) 62 (evenRows i) &&
      checkOddTrace (start+i) 73 (oddRows i)

theorem checkedPhaseRange_sound {start count : ℕ} {evenRows oddRows : ℕ → List ℕ}
    (h : checkPhaseRange start count evenRows oddRows = true) (r : ℕ)
    (hr₁ : start ≤ r) (hr₂ : r < start+count) :
    evenAccept periodicWord r 62 = false ∧ oddAccept periodicWord r 73 = false := by
  have hi : r-start ∈ List.range count := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp h (r-start) hi
  have hrt : start+(r-start) = r := by omega
  simp only [hrt, Bool.and_eq_true] at hrow
  exact ⟨evenAccept_rejects_of_trace hrow.1, oddAccept_rejects_of_trace hrow.2⟩

end CantorUniformTranslation
