import MathProblems.TernarySixPalindromes.CertificateGenerated.Stage06

namespace TernarySixPalindromes

/-- Exhaustion of the reduced ternary frontier at length nineteen. -/
theorem certificateFrontier_19_empty : certificateFrontier 19 = [] :=
  PrefixCertificate.frontier_eq_19

end TernarySixPalindromes
