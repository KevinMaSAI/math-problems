import MathProblems.TernarySixPalindromes.Desubstitution
import MathProblems.TernarySixPalindromes.ForbiddenPatterns
import MathProblems.TernarySixPalindromes.RootLength
import MathProblems.TernarySixPalindromes.Quantitative

namespace TernarySixPalindromes

/-- At any depth, a desubstituted interior still lifts to a factor of the original word. -/
theorem exists_descent (v : BinaryWord) (hf : NineFourthFree (encode v)) (r : Nat) :
    ∃ z : BinaryWord, IsFactor (tmIter r z) v ∧
      v.length + 4 ≤ 2 ^ r * (z.length + 4) := by
  induction r with
  | zero => exact ⟨v, List.infix_refl _, by simp⟩
  | succ r ih =>
    obtain ⟨z, hz, hlen⟩ := ih
    have hav := avoidsForbidden_of_iterate_factor r hf hz
    obtain ⟨p, y, q, hcut, hp, hq⟩ := exists_tm_cut z hav
    have hinner : IsFactor (tm y) z := factor_iff_exists.mpr ⟨p, q, hcut⟩
    have hlen' : z.length ≤ 2 * y.length + 4 := by
      have hc := congrArg List.length hcut
      simp only [List.length_append, tm_length] at hc
      omega
    have hnext : IsFactor (tmIter r (tm y)) v := (tmIter_factor r hinner).trans hz
    refine ⟨y, ?_, shifted_length_iter_step hlen hlen'⟩
    rw [tmIter_add r 1 y]
    exact hnext

theorem exists_iterated_letter (v : BinaryWord) (hf : NineFourthFree (encode v))
    (r : Nat) (hsize : 4 * 2 ^ r < v.length + 4) :
    ∃ d : Bool, IsFactor (tmIter r [d]) v := by
  obtain ⟨z, hz, hlen⟩ := exists_descent v hf r
  cases z with
  | nil =>
    simp only [List.length_nil, Nat.zero_add] at hlen
    rw [Nat.mul_comm] at hlen
    omega
  | cons d zs =>
    have hs : IsFactor [d] (d :: zs) := by
      exact factor_iff_exists.mpr ⟨[], zs, rfl⟩
    exact ⟨d, (tmIter_factor r hs).trans hz⟩

theorem encoded_has_explicit_square (v : BinaryWord) (hf : NineFourthFree (encode v))
    (s : Nat) (hsize : 4 * 2 ^ (s+3) < v.length + 4) :
    ∃ U : Word, HasSquareRoot (encode v) U ∧ U.length = rootLength s := by
  obtain ⟨d, hd⟩ := exists_iterated_letter v hf (s+3) hsize
  exact tmIter_encoded_square s d hd

/-- Transport a square through the alphabet relabeling and the factor inclusion. -/
theorem transport_root {w v u : Word} (f : Letter → Letter)
    (hu : HasSquareRoot v u) (hv : IsFactor (v.map f) w) :
    HasSquareRoot w (u.map f) := by
  constructor
  · intro h
    apply hu.1
    cases u with
    | nil => rfl
    | cons a as => simp at h
  · obtain ⟨p, q, he⟩ := factor_iff_exists.mp hu.2
    have hmap : IsFactor (u.map f ++ u.map f) (v.map f) := by
      apply factor_iff_exists.mpr
      exact ⟨p.map f, q.map f, by simp [he, List.map_append]⟩
    exact hmap.trans hv

end TernarySixPalindromes
