import MathProblems.SymmetricUnitaryFive.Verification
import MathProblems.SymmetricUnitaryFive.Dimension
import MathProblems.SymmetricUnitaryFive.Agreement

namespace SymmetricUnitaryFive

/-- The verified construction packaged as a basis of the symmetric submodule. -/
noncomputable def explicitBasisFive : Module.Basis (Fin 15) ℂ symmetricSubmoduleFive :=
  basisOfTraceGramFive explicitMatrices explicit_symmetry explicit_gram

@[simp] theorem explicitBasisFive_apply (i : Fin 15) :
    (explicitBasisFive i : MatrixFive) = explicitMatrices i :=
  basisOfTraceGramFive_apply explicitMatrices explicit_symmetry explicit_gram i

theorem explicit_symmetric_unitary_orthogonal_basis_five :
    (∀ i, (explicitMatrices i).transpose = explicitMatrices i) ∧
    (∀ i, explicitMatrices i * (explicitMatrices i).conjTranspose = 1) ∧
    (∀ i, (explicitMatrices i).conjTranspose * explicitMatrices i = 1) ∧
    (∀ i j, Matrix.trace (explicitMatrices i * (explicitMatrices j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) ∧
    LinearIndependent ℂ explicitMatrices ∧
    (∀ A : MatrixFive, A ∈ Submodule.span ℂ (Set.range explicitMatrices) ↔
      A.transpose = A) := by
  exact ⟨explicit_symmetry, explicit_unitarity, explicit_unitarity_other, explicit_gram,
    linearIndependent_and_span explicitMatrices explicit_symmetry explicit_gram⟩

theorem exists_symmetric_unitary_orthogonal_basis_five :
    ∃ M : Fin 15 → Matrix (Fin 5) (Fin 5) ℂ,
      (∀ i, (M i).transpose = M i) ∧
      (∀ i, M i * (M i).conjTranspose = 1) ∧
      (∀ i, (M i).conjTranspose * M i = 1) ∧
      (∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
        if i = j then (5 : ℂ) else 0) ∧
      LinearIndependent ℂ M ∧
      (∀ A : Matrix (Fin 5) (Fin 5) ℂ, A ∈ Submodule.span ℂ (Set.range M) ↔
        A.transpose = A) :=
  ⟨explicitMatrices, explicit_symmetric_unitary_orthogonal_basis_five⟩

end SymmetricUnitaryFive
