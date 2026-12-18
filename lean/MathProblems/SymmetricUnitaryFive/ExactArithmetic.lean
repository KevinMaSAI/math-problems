import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Integer certificates for computations in the cyclic coefficient algebra.
The evaluator is sound even though the representation is not unique. -/

namespace SymmetricUnitaryFive.Exact

structure Cyc where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq

namespace Cyc

def ofInt (n : ℤ) : Cyc := ⟨n, 0, 0, 0, 0⟩

def w : Cyc := ⟨0, 1, 0, 0, 0⟩

def zero : Cyc := ofInt 0

def one : Cyc := ofInt 1

def add (a b : Cyc) : Cyc :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩

def neg (a : Cyc) : Cyc := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩

def reverse (a : Cyc) : Cyc := ⟨a.c0, a.c4, a.c3, a.c2, a.c1⟩

/-- Multiplication by cyclic convolution, reducing exponents modulo five. -/
def mul (a b : Cyc) : Cyc :=
  ⟨a.c0 * b.c0 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + a.c3 * b.c4 + a.c4 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + a.c4 * b.c4,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

/-- This test recognizes a scalar multiple of the fifth cyclotomic relation. -/
def isZero (a : Cyc) : Bool :=
  decide (a.c1 = a.c0 ∧ a.c2 = a.c0 ∧ a.c3 = a.c0 ∧ a.c4 = a.c0)

noncomputable def eval (z : ℂ) (a : Cyc) : ℂ :=
  (a.c0 : ℂ) + (a.c1 : ℂ) * z + (a.c2 : ℂ) * z ^ 2 +
    (a.c3 : ℂ) * z ^ 3 + (a.c4 : ℂ) * z ^ 4

theorem eval_ofInt (z : ℂ) (n : ℤ) : eval z (ofInt n) = (n : ℂ) := by
  simp [eval, ofInt]

theorem eval_zero (z : ℂ) : eval z zero = 0 := by simp [zero, eval_ofInt]

theorem eval_one (z : ℂ) : eval z one = 1 := by simp [one, eval_ofInt]

theorem eval_w (z : ℂ) : eval z w = z := by simp [eval, w]

theorem eval_add (z : ℂ) (a b : Cyc) : eval z (add a b) = eval z a + eval z b := by
  simp only [eval, add, Int.cast_add]
  ring

theorem eval_neg (z : ℂ) (a : Cyc) : eval z (neg a) = -eval z a := by
  simp only [eval, neg, Int.cast_neg]
  ring

private theorem pow_wrap (z : ℂ) (h : z ^ 5 = 1) (k : ℕ) : z ^ (5 + k) = z ^ k := by
  rw [pow_add, h, one_mul]

theorem eval_mul (z : ℂ) (h : z ^ 5 = 1) (a b : Cyc) :
    eval z (mul a b) = eval z a * eval z b := by
  have h5 : z ^ 5 = z ^ 0 := by simpa using h
  have h6 : z ^ 6 = z ^ 1 := pow_wrap z h 1
  have h7 : z ^ 7 = z ^ 2 := pow_wrap z h 2
  have h8 : z ^ 8 = z ^ 3 := pow_wrap z h 3
  simp only [eval, mul, Int.cast_add, Int.cast_mul]
  linear_combination -(a.c1 : ℂ) * (b.c4 : ℂ) * h5
    - (a.c2 : ℂ) * (b.c3 : ℂ) * h5
    - (a.c2 : ℂ) * (b.c4 : ℂ) * h6
    - (a.c3 : ℂ) * (b.c2 : ℂ) * h5
    - (a.c3 : ℂ) * (b.c3 : ℂ) * h6
    - (a.c3 : ℂ) * (b.c4 : ℂ) * h7
    - (a.c4 : ℂ) * (b.c1 : ℂ) * h5
    - (a.c4 : ℂ) * (b.c2 : ℂ) * h6
    - (a.c4 : ℂ) * (b.c3 : ℂ) * h7
    - (a.c4 : ℂ) * (b.c4 : ℂ) * h8

theorem eval_reverse (z : ℂ) (h : z ^ 5 = 1) (hc : star z = z ^ 4) (a : Cyc) :
    eval z (reverse a) = star (eval z a) := by
  have h8 : z ^ 8 = z ^ 3 := pow_wrap z h 3
  have h12 : z ^ 12 = z ^ 2 := (pow_wrap z h 7).trans (pow_wrap z h 2)
  have h16 : z ^ 16 = z ^ 1 :=
    (pow_wrap z h 11).trans ((pow_wrap z h 6).trans (pow_wrap z h 1))
  have hc' : (starRingEnd ℂ) z = z ^ 4 := hc
  change eval z (reverse a) = (starRingEnd ℂ) (eval z a)
  simp only [eval, reverse, map_add, map_mul, map_pow, map_intCast, hc', ← pow_mul]
  linear_combination -(a.c2 : ℂ) * h8 - (a.c3 : ℂ) * h12 - (a.c4 : ℂ) * h16

theorem eval_eq_zero_of_isZero (z : ℂ)
    (h : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) (a : Cyc) (ha : isZero a = true) :
    eval z a = 0 := by
  have he : a.c1 = a.c0 ∧ a.c2 = a.c0 ∧ a.c3 = a.c0 ∧ a.c4 = a.c0 := of_decide_eq_true ha
  rcases he with ⟨h1, h2, h3, h4⟩
  rw [eval, h1, h2, h3, h4]
  linear_combination (a.c0 : ℂ) * h

end Cyc

structure Elt where
  re : Cyc
  im : Cyc
  deriving DecidableEq

def ofInt (n : ℤ) : Elt := ⟨Cyc.ofInt n, Cyc.zero⟩

def w : Elt := ⟨Cyc.w, Cyc.zero⟩

def s : Elt := ⟨Cyc.zero, Cyc.one⟩

def relation : Cyc := ⟨-7, 8, 0, 0, 8⟩

instance : Zero Elt := ⟨ofInt 0⟩
instance : One Elt := ⟨ofInt 1⟩
instance : Add Elt := ⟨fun a b => ⟨a.re.add b.re, a.im.add b.im⟩⟩
instance : Neg Elt := ⟨fun a => ⟨a.re.neg, a.im.neg⟩⟩
instance : Sub Elt := ⟨fun a b => a + -b⟩
instance : Mul Elt := ⟨fun a b =>
  ⟨(a.re.mul b.re).add ((a.im.mul b.im).mul relation),
   (a.re.mul b.im).add (a.im.mul b.re)⟩⟩
instance : Star Elt := ⟨fun a => ⟨a.re.reverse, a.im.reverse.neg⟩⟩

def isZero (a : Elt) : Bool := a.re.isZero && a.im.isZero

noncomputable def eval (z u : ℂ) (a : Elt) : ℂ := a.re.eval z + a.im.eval z * u

theorem eval_ofInt (z u : ℂ) (n : ℤ) : eval z u (ofInt n) = (n : ℂ) := by
  simp [eval, ofInt, Cyc.eval_ofInt, Cyc.eval_zero]

theorem eval_zero (z u : ℂ) : eval z u 0 = 0 := by
  change eval z u (ofInt 0) = 0
  simp [eval_ofInt]

theorem eval_one (z u : ℂ) : eval z u 1 = 1 := by
  change eval z u (ofInt 1) = 1
  simp [eval_ofInt]

theorem eval_w (z u : ℂ) : eval z u w = z := by
  simp [eval, w, Cyc.eval_w, Cyc.eval_zero]

theorem eval_s (z u : ℂ) : eval z u s = u := by
  simp [eval, s, Cyc.eval_one, Cyc.eval_zero]

theorem eval_add (z u : ℂ) (a b : Elt) : eval z u (a + b) = eval z u a + eval z u b := by
  change (a.re.add b.re).eval z + (a.im.add b.im).eval z * u = _
  simp only [eval, Cyc.eval_add]
  ring

theorem eval_neg (z u : ℂ) (a : Elt) : eval z u (-a) = -eval z u a := by
  change a.re.neg.eval z + a.im.neg.eval z * u = _
  simp only [eval, Cyc.eval_neg]
  ring

theorem eval_sub (z u : ℂ) (a b : Elt) : eval z u (a - b) = eval z u a - eval z u b := by
  change eval z u (a + -b) = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mul (z u : ℂ) (hz : z ^ 5 = 1) (hu : u ^ 2 = 8 * z + 8 * z ^ 4 - 7)
    (a b : Elt) : eval z u (a * b) = eval z u a * eval z u b := by
  change ((a.re.mul b.re).add ((a.im.mul b.im).mul relation)).eval z +
    ((a.re.mul b.im).add (a.im.mul b.re)).eval z * u = _
  simp only [eval, Cyc.eval_add, Cyc.eval_mul z hz]
  have hr : relation.eval z = 8 * z + 8 * z ^ 4 - 7 := by
    simp [relation, Cyc.eval]
    ring
  rw [hr, ← hu]
  ring

theorem eval_star (z u : ℂ) (hz : z ^ 5 = 1) (hc : star z = z ^ 4)
    (hu : star u = -u) (a : Elt) : eval z u (star a) = star (eval z u a) := by
  change a.re.reverse.eval z + a.im.reverse.neg.eval z * u = star (eval z u a)
  simp only [eval, Cyc.eval_neg, Cyc.eval_reverse z hz hc, star_add, star_mul, hu]
  ring

theorem eval_eq_zero_of_isZero (z u : ℂ)
    (h : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) (a : Elt) (ha : isZero a = true) :
    eval z u a = 0 := by
  change (a.re.isZero && a.im.isZero) = true at ha
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp ha
  simp [eval, Cyc.eval_eq_zero_of_isZero z h _ h1, Cyc.eval_eq_zero_of_isZero z h _ h2]

theorem eval_eq_of_isZero_sub (z u : ℂ)
    (h : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) (a b : Elt) (hab : isZero (a - b) = true) :
    eval z u a = eval z u b := by
  exact sub_eq_zero.mp ((eval_sub z u a b).symm.trans (eval_eq_zero_of_isZero z u h _ hab))

end SymmetricUnitaryFive.Exact
