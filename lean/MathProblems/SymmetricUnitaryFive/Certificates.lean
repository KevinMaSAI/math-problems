import MathProblems.SymmetricUnitaryFive.NumeratorTable

namespace SymmetricUnitaryFive
open scoped BigOperators

namespace Exact

/-- The exact residuals for symmetry, row unitarity, and each trace Gram entry. -/
def symmetryResidual (i : Fin 15) (a b : Fin 5) : Elt :=
  cachedNumerator i a b - cachedNumerator i b a

def unitarityResidual (i : Fin 15) (a b : Fin 5) : Elt :=
  sumFive (fun c => cachedNumerator i a c * star (cachedNumerator i b c)) -
    ofInt (if a = b then 48400 else 0)

def gramResidual (i j : Fin 15) : Elt :=
  sumFive (fun a => sumFive (fun b => cachedNumerator i a b * star (cachedNumerator j a b))) -
    ofInt (if i = j then 242000 else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem symmetry_certificate (i : Fin 15) :
    ∀ a b : Fin 5, isZero (symmetryResidual i a b) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem unitarity_certificate (i : Fin 15) :
    ∀ a b : Fin 5, isZero (unitarityResidual i a b) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem gram_certificate (i : Fin 15) :
    ∀ j : Fin 15, isZero (gramResidual i j) = true := by
  fin_cases i <;> decide +kernel

end Exact
end SymmetricUnitaryFive
