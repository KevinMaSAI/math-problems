import Lean

namespace TernarySixPalindromes

/-- Pick the scale by taking successive halves, avoiding real logarithms. -/
theorem exists_power_bracket (b n : Nat) (hb : 0 < b) (hn : b ≤ n) :
    ∃ s : Nat, b * 2 ^ s ≤ n ∧ n < 2 * (b * 2 ^ s) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : n < 2 * b
    · exact ⟨0, by simpa using hn, by simpa using hs⟩
    · have hh : b ≤ n / 2 := by omega
      have hn0 : 0 < n := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨k, hlow, hhigh⟩ := ih (n / 2) hlt hh
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc]
        omega
      · have heq : 2 * (b * 2 ^ (k + 1)) = 4 * (b * 2 ^ k) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]
          change (2 * b) * (2 ^ k * 2) = (2 * 2) * (b * 2 ^ k)
          ac_rfl
        rw [heq]
        omega

/-- A loss of at most four symbols before halving gives this shifted bound. -/
theorem shifted_length_step (a b : Nat) (h : a ≤ 2 * b + 4) :
    a + 4 ≤ 2 * (b + 4) := by omega

theorem shifted_length_iter_step {n m z r : Nat}
    (h : n + 4 ≤ 2 ^ r * (m + 4)) (hstep : m ≤ 2 * z + 4) :
    n + 4 ≤ 2 ^ (r + 1) * (z + 4) := by
  exact Nat.le_trans h (by
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (shifted_length_step m z hstep))

theorem scale_power (s : Nat) : 4 * 2 ^ (s + 3) = 32 * 2 ^ s := by
  rw [Nat.pow_add]
  simp only [show (2 : Nat) ^ 3 = 8 by decide]
  calc
    4 * (2 ^ s * 8) = (4 * 8) * 2 ^ s := by ac_rfl
    _ = 32 * 2 ^ s := rfl

theorem original_scale_sufficient {s L n : Nat}
    (hL : 64 * 2 ^ s ≤ L) (hdecode : L ≤ 2 * n) :
    4 * 2 ^ (s + 3) < n + 4 := by
  rw [scale_power]
  omega

theorem improved_scale_sufficient {s L n : Nat}
    (hL : 48 * 2 ^ s ≤ L) (hdecode : 2 * L ≤ 3 * n + 4) :
    4 * 2 ^ (s + 3) < n + 4 := by
  rw [scale_power]
  omega

end TernarySixPalindromes
