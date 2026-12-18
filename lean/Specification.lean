import MathProblems

open SymmetricUnitaryFive

noncomputable section

namespace ExternalCheck

abbrev Matrix5 := Matrix (Fin 5) (Fin 5) ℂ

def Target (M : Fin 15 → Matrix5) : Prop :=
    (∀ i, (M i).transpose = M i) ∧
    (∀ i, M i * (M i).conjTranspose = 1) ∧
    (∀ i, (M i).conjTranspose * M i = 1) ∧
    (∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) ∧
    LinearIndependent ℂ M ∧
    (∀ A : Matrix5, A ∈ Submodule.span ℂ (Set.range M) ↔ A.transpose = A)

theorem explicit_target : Target explicitMatrices :=
  explicit_symmetric_unitary_orthogonal_basis_five

theorem existential_target : ∃ M : Fin 15 → Matrix5, Target M :=
  exists_symmetric_unitary_orthogonal_basis_five

example : Module.Basis (Fin 15) ℂ symmetricSubmoduleFive := explicitBasisFive
example (i : Fin 15) : (explicitBasisFive i : Matrix5) = explicitMatrices i :=
  explicitBasisFive_apply i

#print axioms explicit_target
#print axioms existential_target

end ExternalCheck

namespace ExternalCantorCheck

def SymmetricFactor (d : ℕ → Fin 3) (s L : ℕ) : Prop :=
  ∀ i : ℕ, i < L → d (s + i) = d (s + (L - 1 - i))

def RealTarget (k : ℕ) : Prop :=
  ∀ t : ℝ, ∃ x ∈ cantorSet, ∀ s L : ℕ,
    SymmetricFactor (Real.digits (Int.fract (x + t)) 3) s L → L ≤ k

theorem real_target : RealTarget 4 :=
  CantorPalindrome.universal_cap_four

theorem rational_target (t : ℚ) :
    ∃ x : ℚ, (x : ℝ) ∈ cantorSet ∧ ∀ s L : ℕ,
      SymmetricFactor (Real.digits (Int.fract ((x + t : ℚ) : ℝ)) 3) s L → L ≤ 4 := by
  obtain ⟨x, hx, hb⟩ := CantorPalindrome.rational_witness_cap_four t
  refine ⟨x, hx, ?_⟩
  rw [Rat.cast_add]
  exact hb

theorem obstruction_target (x : ℝ) (hx : x ∈ cantorSet) :
    ∃ s L : ℕ, (L = 4 ∨ L = 5) ∧ s + L ≤ 13 ∧
      SymmetricFactor (Real.digits (Int.fract (x + 1 / (3 : ℝ)^13)) 3) s L :=
  CantorPalindrome.sharp_obstruction x hx

theorem optimality_target (k : ℕ) : RealTarget k ↔ 4 ≤ k :=
  CantorPalindrome.universal_cap_iff k

theorem least_target : IsLeast {k : ℕ | RealTarget k} 4 :=
  CantorPalindrome.sharp_palindrome_cap

#print axioms real_target
#print axioms rational_target
#print axioms obstruction_target
#print axioms optimality_target
#print axioms least_target

end ExternalCantorCheck

namespace ExternalParkingCheck

open ParkingFunctions

/-- Cardinalities are counted using finite preference functions and the
    sorted rearrangement criterion in the independent reference definitions. -/
theorem full_target {n : ℕ} (hpos : 1 ≤ n) (w : List Sign) (hw : w.length = n-1) :
    (∀ u : List Sign, u.length = n-1 → Reference.size n u ≤ Reference.size n w) ↔
      (n = 1 ∧ w = []) ∨ n = 2 ∨
      (3 ≤ n ∧ Odd n ∧ w = alt .A (n-1)) ∨
      (4 ≤ n ∧ Even n ∧ (w = alt .A (n-1) ∨ w = alt .D (n-1))) :=
  (Reference.maximizes_iff n w).trans (maximizing_encoding_iff hpos w hw)

theorem size_one : Reference.size 1 [] = 1 := by
  rw [Reference.size_eq_classSize]
  exact class_one_empty

theorem size_two :
    Reference.size 2 [.A] = 1 ∧ Reference.size 2 [.D] = 1 ∧ Reference.size 2 [.T] = 1 := by
  simp only [Reference.size_eq_classSize, class_two_ascent, class_two_descent, class_two_tie,
    and_self]

theorem maximum_target {n : ℕ} (hn : 1 ≤ n) :
    maximumClassSize n = Reference.size n (alt .A (n-1)) := by
  rw [Reference.size_eq_classSize, maximum_value hn]

#print axioms full_target
#print axioms size_one
#print axioms size_two
#print axioms maximum_target

end ExternalParkingCheck
