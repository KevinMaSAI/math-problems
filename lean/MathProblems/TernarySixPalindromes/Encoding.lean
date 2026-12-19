import MathProblems.TernarySixPalindromes.Basic

namespace TernarySixPalindromes

def digit (b : Bool) : Fin 3 := if b then 1 else 0

def boundary (u v : BinaryWord) : Word :=
  if u.getLast? = some true ∧ v.head? = some false then [2] else []

def encode : BinaryWord → Word
  | [] => []
  | b :: v => digit b :: (boundary [b] v ++ encode v)

def count10 : BinaryWord → ℕ
  | [] => 0
  | b :: v => (boundary [b] v).length + count10 v

@[simp] theorem boundary_nil_left (v : BinaryWord) : boundary [] v = [] := by simp [boundary]
@[simp] theorem boundary_nil_right (u : BinaryWord) : boundary u [] = [] := by simp [boundary]

@[simp] theorem encode_nil : encode [] = [] := rfl

theorem encode_cons (b : Bool) (v : BinaryWord) :
    encode (b :: v) = digit b :: (boundary [b] v ++ encode v) := rfl

@[simp] theorem encode_singleton (b : Bool) : encode [b] = [digit b] := by
  simp [encode]

theorem encode_length (v : BinaryWord) : (encode v).length = v.length + count10 v := by
  induction v with
  | nil => rfl
  | cons b v ih => rw [encode_cons]; simp only [List.length_cons, List.length_append, ih, count10]; omega

theorem count10_bound : ∀ v : BinaryWord, 2 * count10 v ≤ v.length
  | [] => by decide
  | [b] => by cases b <;> decide
  | a :: b :: v => by
    have ih := count10_bound (b :: v)
    have ih' := count10_bound v
    cases a <;> cases b <;>
      simp [count10, boundary] at ih ⊢ <;> omega

theorem encode_length_bound (v : BinaryWord) : 2 * (encode v).length ≤ 3 * v.length := by
  rw [encode_length]
  have := count10_bound v
  omega

theorem encode_append (u v : BinaryWord) :
    encode (u ++ v) = encode u ++ boundary u v ++ encode v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases u with
    | nil => simp [encode_cons]
    | cons c u =>
      simpa [encode_cons, boundary, List.append_assoc] using
        congrArg (fun w => digit b :: (boundary [b] (c :: u) ++ w)) ih

theorem encode_factor {u v : BinaryWord} (h : IsFactor u v) :
    IsFactor (encode u) (encode v) := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨encode x ++ boundary x (u ++ y), boundary u y ++ encode y, ?_⟩
  simp only [List.append_assoc]
  rw [encode_append x, encode_append u]
  simp only [List.append_assoc]

theorem encode_square {u v : BinaryWord} (hu : u.head? = some true)
    (h : IsFactor (u ++ u) v) : IsFactor (encode u ++ encode u) (encode v) := by
  have e : boundary u u = [] := by simp [boundary, hu]
  simpa [encode_append u, e] using encode_factor h

end TernarySixPalindromes
