import MathProblems.TernarySixPalindromes.Basic

namespace TernarySixPalindromes

/-- The Thue–Morse morphism, with images 01 and 10. -/
def tm (w : BinaryWord) : BinaryWord := w.flatMap (fun b => [b, !b])

def tmIter : ℕ → BinaryWord → BinaryWord
  | 0, w => w
  | s + 1, w => tm (tmIter s w)

@[simp] theorem tm_nil : tm [] = [] := rfl

@[simp] theorem tm_cons (b : Bool) (w : BinaryWord) :
    tm (b :: w) = b :: (!b) :: tm w := rfl

@[simp] theorem tm_append (u v : BinaryWord) :
    tm (u ++ v) = tm u ++ tm v := List.flatMap_append

@[simp] theorem tm_length (w : BinaryWord) : (tm w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]; omega

@[simp] theorem tmIter_zero (w : BinaryWord) : tmIter 0 w = w := rfl

@[simp] theorem tmIter_succ (s : ℕ) (w : BinaryWord) :
    tmIter (s + 1) w = tm (tmIter s w) := rfl

@[simp] theorem tmIter_append (s : ℕ) (u v : BinaryWord) :
    tmIter s (u ++ v) = tmIter s u ++ tmIter s v := by
  induction s <;> simp_all

@[simp] theorem tmIter_length (s : ℕ) (w : BinaryWord) :
    (tmIter s w).length = 2 ^ s * w.length := by
  induction s with
  | zero => simp
  | succ s ih => simp [ih, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

theorem tmIter_add (s t : ℕ) (w : BinaryWord) :
    tmIter (s + t) w = tmIter s (tmIter t w) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.succ_add, tmIter_succ, ih, tmIter_succ]

theorem tmIter_factor (s : ℕ) {u v : BinaryWord} (h : IsFactor u v) :
    IsFactor (tmIter s u) (tmIter s v) := by
  obtain ⟨p,q, rfl⟩ := h
  exact ⟨tmIter s p, tmIter s q, by simp⟩

theorem tmIter_succ_single (s : ℕ) (b : Bool) :
    tmIter (s+1) [b] = tmIter s [b] ++ tmIter s [!b] := by
  rw [tmIter_add]
  exact tmIter_append s [b] [!b]

theorem tmIter_square (s : ℕ) (b : Bool) :
    IsFactor (tmIter s [true] ++ tmIter s [true]) (tmIter (s+3) [b]) := by
  rw [tmIter_add, ← tmIter_append]
  apply tmIter_factor
  cases b
  · exact ⟨[false], [false,true,false,false,true], rfl⟩
  · exact ⟨[true,false,false,true,false], [false], rfl⟩

theorem tmIter_two_descent (b : Bool) : IsFactor [true,false] (tmIter 2 [b]) := by
  cases b
  · exact ⟨[false,true], [], rfl⟩
  · exact ⟨[], [false,true], rfl⟩

theorem tmIter_head (s : ℕ) (b : Bool) : (tmIter s [b]).head? = some b := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [tmIter_succ_single, List.head?_append, ih]
    rfl

theorem tm_complement (w : BinaryWord) :
    (tm w).map not = tm (w.map not) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

theorem tmIter_complement (s : ℕ) (w : BinaryWord) :
    (tmIter s w).map not = tmIter s (w.map not) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [tmIter_succ, tmIter_succ, tm_complement, ih]

theorem tmIter_single_complement (s : ℕ) (b : Bool) :
    (tmIter s [b]).map not = tmIter s [!b] :=
  tmIter_complement s [b]

theorem tmIter_last (s : ℕ) (b : Bool) :
    (tmIter s [b]).getLast? = some (if s % 2 = 0 then b else !b) := by
  induction s generalizing b with
  | zero => simp
  | succ s ih =>
    rw [tmIter_succ_single, List.getLast?_append, ih]
    by_cases hs : s % 2 = 0
    · have ht : (s + 1) % 2 ≠ 0 := by omega
      simp [hs, ht]
    · have ht : (s + 1) % 2 = 0 := by omega
      simp [hs, ht]

end TernarySixPalindromes
