import MathProblems.TernarySixPalindromes.CertificateComputation

namespace TernarySixPalindromes

/-- The length-nineteen certificate gives the structural properties at all greater lengths. -/
theorem structural_of_length {w : List (Fin 3)} (hlen : 19 ≤ w.length)
    (hf : NineFourthFree w) (hp : AtMostSixPalindromes w) :
    (∀ a : Fin 3, a ∈ w) ∧
      ∃ a b : Fin 3, a ≠ b ∧ IsFactor [a,a] w ∧ IsFactor [b,b] w := by
  change CatalogueGood w
  by_contra hbad
  have h := mem_frontier_of_bad w hf hp hbad 19 hlen
  simp [certificateFrontier_19_empty] at h

end TernarySixPalindromes
