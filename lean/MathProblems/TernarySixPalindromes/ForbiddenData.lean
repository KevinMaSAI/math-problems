import MathProblems.TernarySixPalindromes.Basic

namespace TernarySixPalindromes

/-- The six factors used to detect a Thue–Morse pairing alignment. -/
def forbiddenBinary : List BinaryWord :=
  [[false, false, false], [true, true, true],
   [false, true, false, true, false], [true, false, true, false, true],
   [true, false, false, true, false, false, true],
   [false, true, true, false, true, true, false]]

def AvoidsForbidden (z : BinaryWord) : Prop :=
  ∀ b ∈ forbiddenBinary, ¬ IsFactor b z

end TernarySixPalindromes
