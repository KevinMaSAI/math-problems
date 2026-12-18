import MathProblems.CantorPalindrome.Automaton
import MathProblems.CantorPalindrome.InfinitePath
import MathProblems.CantorPalindrome.PeriodicPath

/-! # Finite and infinite paths for the upper-bound automaton -/

namespace CantorPalindrome

abbrev BoundedState := {p : State // p.2.length ≤ 5}

private instance : Finite BoundedState :=
  Finite.of_injective (fun s : BoundedState =>
      (s.val.1, fun i : Fin 5 => s.val.2[i.val]?)) <| by
    intro s t h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p : Fin 2 × (Fin 5 → Option Digit) => p.1) h
    · apply List.ext_getElem?
      intro i
      by_cases hi : i < 5
      · exact congrFun (congrArg (fun p : Fin 2 × (Fin 5 → Option Digit) => p.2) h) ⟨i, hi⟩
      · exact (List.getElem?_eq_none (by have hs := s.property; omega)).trans
          (List.getElem?_eq_none (by have ht := t.property; omega)).symm

def shiftPrefix (u : TernaryWord) (n : ℕ) : List Digit :=
  List.ofFn (fun i : Fin n => u i.val)

private theorem prefix_succ (u : TernaryWord) (n : ℕ) :
    shiftPrefix u (n+1) = shiftPrefix u n ++ [u n] := by
  simpa [shiftPrefix] using
    (List.ofFn_succ_last (f := fun i : Fin (n+1) => u i.val))

/-- Each reachable endpoint is backed by a finite history of actual transitions. -/
theorem histories_of_reachable (u : TernaryWord) (n : ℕ)
    (q : State) (hq : q ∈ reachable 4 (shiftPrefix u n)) :
    ∃ f : ℕ → BoundedState, (f 0).val ∈ initial ∧ (f n).val = q ∧
      ∀ i < n, ∃ a y, step 4 (u i) (f i).val (f (i+1)).val a y := by
  induction n generalizing q with
  | zero =>
    have hinit : q ∈ initial := hq
    exact ⟨fun _ => ⟨q, by rw [initial_length hinit]; decide⟩, hinit, rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    rw [prefix_succ, reachable_append_singleton, List.mem_flatMap] at hq
    obtain ⟨p, hp, hq⟩ := hq
    obtain ⟨a, y, he⟩ := next_iff.mp hq
    obtain ⟨f, h0, hn, hf⟩ := ih p hp
    let g (i : ℕ) : BoundedState :=
      if i = n+1 then ⟨q, step_target_length he⟩ else f i
    refine ⟨g, ?_, ?_, ?_⟩
    · simpa [g] using h0
    · simp [g]
    · intro i hi
      by_cases hei : i = n
      · subst i
        exact ⟨a,y, by simpa [g, hn] using he⟩
      · obtain ⟨b,z,hb⟩ := hf i (by omega)
        exact ⟨b,z, by simpa [g, hei, show i ≠ n+1 by omega]
          using hb⟩

/-- A coherent infinite path of actual labeled transitions exists for every shift stream. -/
theorem exists_automaton_path_four (u : TernaryWord)
    (hreachable : ∀ us : List Digit, ∃ q, q ∈ reachable 4 us) :
    ∃ s : ℕ → State, ∃ a y : TernaryWord, s 0 ∈ initial ∧
      ∀ i, step 4 (u i) (s i) (s (i+1)) (a i) (y i) := by
  have h (n : ℕ) : ∃ f : ℕ → BoundedState, (f 0).val ∈ initial ∧
      ∀ i < n, ∃ a y, step 4 (u i) (f i).val (f (i+1)).val a y := by
    obtain ⟨q, hqmem⟩ := hreachable (shiftPrefix u n)
    obtain ⟨f, h0, _, hf⟩ := histories_of_reachable u n q hqmem
    exact ⟨f, h0, hf⟩
  obtain ⟨f, h0, hf⟩ := exists_infinite_path
    (fun p : BoundedState => p.val ∈ initial)
    (fun i p q => ∃ a y, step 4 (u i) p.val q.val a y) h
  let a (i : ℕ) := Classical.choose (hf i)
  let y (i : ℕ) := Classical.choose (Classical.choose_spec (hf i))
  exact ⟨fun i => (f i).val, a, y, h0,
    fun i => Classical.choose_spec (Classical.choose_spec (hf i))⟩

/-- When the shift is ultimately periodic, the path can be chosen with
an ultimately periodic sequence of Cantor digits. -/
theorem exists_periodic_automaton_path_four (u : TernaryWord)
    (hreachable : ∀ us : List Digit, ∃ q, q ∈ reachable 4 us)
    (hu : ∃ N P : ℕ, 0 < P ∧ ∀ i ≥ N, u (i+P) = u i) :
    ∃ s : ℕ → State, ∃ a y : TernaryWord, s 0 ∈ initial ∧
      (∀ i, step 4 (u i) (s i) (s (i+1)) (a i) (y i)) ∧
      ∃ N P : ℕ, 0 < P ∧ ∀ i ≥ N, a (i+P) = a i := by
  obtain ⟨s, a, y, h0, hs⟩ := exists_automaton_path_four u hreachable
  have hlen (i : ℕ) : (s i).2.length ≤ 5 := by
    cases i with
    | zero => simp [initial_length h0]
    | succ i => exact step_target_length (hs i)
  obtain ⟨s', l', h0', hs', N, P, hp, hper⟩ := exists_periodic_labeled_path u
    (fun p : BoundedState => p.val ∈ initial)
    (fun d p q (l : Digit × Digit) => step 4 d p.val q.val l.1 l.2)
    hu (fun i => ⟨s i, hlen i⟩) (fun i => (a i, y i)) h0 hs
  exact ⟨fun i => (s' i).val, fun i => (l' i).1, fun i => (l' i).2,
    h0', hs', N, P, hp, fun i hi => congrArg Prod.fst (hper i hi).2⟩

end CantorPalindrome
