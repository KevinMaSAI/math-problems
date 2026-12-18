import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace ParkingFunctions

/-- Ascending, descending, and tied comparisons. -/
inductive Sign where
  | A | D | T
  deriving DecidableEq, Repr

@[simp] def Sign.flip : Sign → Sign
  | .A => .D
  | .D => .A
  | .T => .T

@[simp] theorem Sign.flip_flip (d : Sign) : d.flip.flip = d := by
  cases d <;> rfl

/-- Compare consecutive positive preferences, with a separate tie symbol. -/
def compareSign (x y : ℕ) : Sign :=
  if x < y then .A else if y < x then .D else .T

@[simp] theorem compareSign_eq_A {x y : ℕ} : compareSign x y = .A ↔ x < y := by
  unfold compareSign
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

@[simp] theorem compareSign_eq_D {x y : ℕ} : compareSign x y = .D ↔ y < x := by
  unfold compareSign
  split
  · have : ¬ y < x := by omega
    simp [this]
  · split <;> simp [*]

@[simp] theorem compareSign_eq_T {x y : ℕ} : compareSign x y = .T ↔ x = y := by
  unfold compareSign
  split
  · have : x ≠ y := by omega
    simp [this]
  · split
    · have : x ≠ y := by omega
      simp [this]
    · have : x = y := by omega
      simp [this]

theorem compareSign_swap (x y : ℕ) :
    compareSign y x = (compareSign x y).flip := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · rw [compareSign_eq_D.mpr h, compareSign_eq_A.mpr h]
    rfl
  · rw [compareSign_eq_T.mpr rfl]
    rfl
  · rw [compareSign_eq_A.mpr h, compareSign_eq_D.mpr h]
    rfl

def encode : List ℕ → List Sign
  | x :: y :: a => compareSign x y :: encode (y :: a)
  | _ => []

@[simp] theorem encode_nil : encode [] = [] := rfl
@[simp] theorem encode_singleton (x : ℕ) : encode [x] = [] := rfl
@[simp] theorem encode_cons_cons (x y : ℕ) (a : List ℕ) :
    encode (x :: y :: a) = compareSign x y :: encode (y :: a) := rfl

/-- The alternating comparison word starting in direction `d`. -/
@[simp] def alt (d : Sign) : ℕ → List Sign
  | 0 => []
  | m+1 => d :: alt d.flip m

/-- The threshold formulation with one-based positive preferences. -/
def IsParking (a : List ℕ) : Prop :=
  (∀ x ∈ a, 0 < x) ∧ ∀ t : ℕ, t ≤ a.length → t ≤ (a.filter (· ≤ t)).length

end ParkingFunctions
