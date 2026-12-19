import MathProblems.TernarySixPalindromes.RunStructure
import MathProblems.TernarySixPalindromes.Certificate

namespace TernarySixPalindromes

/-- Every admissible length-19-or-longer word has a binary insertion core after relabeling. -/
theorem exists_encoded_factor (w : Word) (hlen : 19 ≤ w.length)
    (hf : NineFourthFree w) (hp : AtMostSixPalindromes w) :
    ∃ e : Letter ≃ Letter, ∃ v : BinaryWord,
      IsFactor ((encode v).map e) w ∧ w.length ≤ (encode v).length + 2 :=
  exists_encoded_factor_of_structure w (by omega) hf hp (structural_of_length hlen hf hp)

end TernarySixPalindromes
