import MathProblems.CantorUniformTranslation.Generated.PhaseBlock00
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock01
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock02
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock03
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock04
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock05
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock06
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock07
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock08
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock09
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock10
import MathProblems.CantorUniformTranslation.Generated.PhaseBlock11

/-! Kernel-checked rejection for both forbidden lengths at all starting positions. -/

namespace CantorUniformTranslation

private theorem checkedPhases (r : ℕ) (hr : r < 142) :
    evenAccept periodicWord r 62 = false ∧ oddAccept periodicWord r 73 = false := by
  by_cases h0 : r < 12
  · exact phaseBlock00 r (by omega) h0
  by_cases h1 : r < 24
  · exact phaseBlock01 r (by omega) h1
  by_cases h2 : r < 36
  · exact phaseBlock02 r (by omega) h2
  by_cases h3 : r < 48
  · exact phaseBlock03 r (by omega) h3
  by_cases h4 : r < 60
  · exact phaseBlock04 r (by omega) h4
  by_cases h5 : r < 72
  · exact phaseBlock05 r (by omega) h5
  by_cases h6 : r < 84
  · exact phaseBlock06 r (by omega) h6
  by_cases h7 : r < 96
  · exact phaseBlock07 r (by omega) h7
  by_cases h8 : r < 108
  · exact phaseBlock08 r (by omega) h8
  by_cases h9 : r < 120
  · exact phaseBlock09 r (by omega) h9
  by_cases h10 : r < 132
  · exact phaseBlock10 r (by omega) h10
  exact phaseBlock11 r (by omega) hr

/-- A 124-digit palindrome cannot pass the finite check in any phase. -/
theorem even124_phase (s : Fin 142) : evenAccept periodicWord s.val 62 = false :=
  (checkedPhases s.val s.isLt).1

/-- A 147-digit palindrome cannot pass the finite check in any phase. -/
theorem odd147_phase (s : Fin 142) : oddAccept periodicWord s.val 73 = false :=
  (checkedPhases s.val s.isLt).2

theorem periodicWord_start_mod (s k : ℕ) :
    periodicWord (s+k) = periodicWord (s%142+k) := by
  unfold periodicWord
  exact congrArg period (Fin.ext (Nat.mod_add_mod s 142 k).symm)

/-- The finite certificate covers every natural starting position, not just
the explicit 142 representatives. -/
theorem even124_every_start (s : ℕ) : evenAccept periodicWord s 62 = false := by
  rw [evenAccept_congr periodicWord periodicWord s (s%142) 62 (periodicWord_start_mod s)]
  exact even124_phase ⟨s%142, Nat.mod_lt _ (by decide)⟩

theorem odd147_every_start (s : ℕ) : oddAccept periodicWord s 73 = false := by
  rw [oddAccept_congr periodicWord periodicWord s (s%142) 73 (periodicWord_start_mod s)]
  exact odd147_phase ⟨s%142, Nat.mod_lt _ (by decide)⟩

end CantorUniformTranslation
