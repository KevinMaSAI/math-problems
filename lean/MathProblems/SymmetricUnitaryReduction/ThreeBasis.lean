import MathProblems.SymmetricUnitaryReduction.Basis
import MathProblems.SymmetricUnitaryReduction.ExplicitThree

namespace SymmetricUnitaryReduction

private theorem odd_three : Odd (3 : ℕ) := ⟨1, rfl⟩

private theorem three_equations :
    ∀ i j : Fin (m 3), i < j → scalar (q 3) (threeC i) (threeC j) (threeMu i) (threeMu j) = 0 :=
  fun i j hij => three_scalar_offDiagonal i j hij.ne

/-- The exact radical parameters yield a basis through the general theorem. -/
noncomputable def three_basis : Module.Basis (Fin 2 × ZMod 3) ℂ (Sym 3) :=
  reduction_basis odd_three threeC threeMu threeMu_admissible three_equations

@[simp] theorem three_basis_apply (p : Fin 2 × ZMod 3) :
    (three_basis p : Mat 3) = family (n := 3) threeC threeMu p :=
  reduction_basis_apply odd_three threeC threeMu threeMu_admissible three_equations p

theorem three_gram (p z : Fin 2 × ZMod 3) :
    hs (family (n := 3) threeC threeMu p) (family (n := 3) threeC threeMu z) =
      if p = z then (3 : ℂ) else 0 :=
  reduction_gram odd_three threeC threeMu threeMu_admissible three_equations p z

theorem three_symmetry_unitarity (p : Fin 2 × ZMod 3) :
    (family (n := 3) threeC threeMu p).transpose = family (n := 3) threeC threeMu p ∧
    family (n := 3) threeC threeMu p * (family (n := 3) threeC threeMu p).conjTranspose = 1 ∧
    (family (n := 3) threeC threeMu p).conjTranspose * family (n := 3) threeC threeMu p = 1 :=
  ⟨mat_transpose _ _ _ (threeMu_admissible p.1),
    mat_mul_conjTranspose _ _ _ (threeMu_admissible p.1),
    mat_conjTranspose_mul _ _ _ (threeMu_admissible p.1)⟩

end SymmetricUnitaryReduction
