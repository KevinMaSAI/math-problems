import MathProblems.TernarySixPalindromes.RootLength
import MathProblems.TernarySixPalindromes.OptimalThresholdCertificate

namespace TernarySixPalindromes

/-- The two hypotheses imposed on the input word. -/
def Admissible (W : Word) : Prop :=
  NineFourthFree W ∧ AtMostSixPalindromes W

/-- A square with a root from the distinguished length sequence. -/
def PrescribedSquare (W U : Word) : Prop :=
  HasSquareRoot W U ∧ ∃ s : ℕ, U.length = rootLength s

/-- Strict proportional guarantee for admissible words starting at a given length. -/
def Guarantee (C N : ℕ) : Prop :=
  ∀ W : Word, N ≤ W.length → NineFourthFree W → AtMostSixPalindromes W →
    ∃ s : ℕ, ∃ U : Word,
      HasSquareRoot W U ∧ U.length = rootLength s ∧ W.length < C * U.length

theorem Guarantee.mono {C C' N N' : ℕ} (h : Guarantee C N)
    (hC : C ≤ C') (hN : N ≤ N') : Guarantee C' N' := by
  intro W hL hf hp
  obtain ⟨s, U, hu, hs, hsize⟩ := h W (hN.trans hL) hf hp
  exact ⟨s, U, hu, hs, hsize.trans_le (Nat.mul_le_mul_right U.length hC)⟩

/-- Every admissible word of length ten contains a square with root length 1, 3, or 5. -/
theorem square_of_length_ten (W : Word) (hL : W.length = 10)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ U : Word, HasSquareRoot W U ∧ (U.length = 1 ∨ U.length = 3 ∨ U.length = 5) := by
  by_contra hn
  have hm := OptimalThresholdSearch.mem_frontier W hf hp hn 10 (by omega)
  rw [List.take_of_length_le (by omega : W.length ≤ 10),
    OptimalThresholdSearch.frontier_ten_empty] at hm
  exact List.not_mem_nil hm

/-- The first ten letters suffice to find a prescribed square without a proportional bound. -/
theorem exists_prescribed_square_from_10 (W : Word) (hL : 10 ≤ W.length)
    (hf : NineFourthFree W) (hp : AtMostSixPalindromes W) :
    ∃ s : ℕ, ∃ U : Word, HasSquareRoot W U ∧ U.length = rootLength s := by
  have hfac := factor_take 10 W
  obtain ⟨U, hU, hlength⟩ := square_of_length_ten (W.take 10)
    (List.length_take_of_le hL) (hf.factor hfac) (hp.factor hfac)
  rcases hlength with h | h | h
  · exact ⟨0, U, hU.factor hfac, h.trans (by decide)⟩
  · exact ⟨1, U, hU.factor hfac, h.trans (by decide)⟩
  · exact ⟨2, U, hU.factor hfac, h.trans (by decide)⟩

end TernarySixPalindromes
