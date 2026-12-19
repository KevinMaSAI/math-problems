import MathProblems.TernarySixPalindromes.OptimalThreshold

namespace TernarySixPalindromes

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! Concrete certificates for the two optimality obstructions. -/

/-- Every slice, including the empty slice. -/
private def counterFactors (w : Word) : List Word :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length - i + 1)).map fun n => (w.drop i).take n

private theorem counterFactors_iff {w v : Word} :
    v ∈ counterFactors w ↔ IsFactor v w := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hi
    exact factor_slice i n w
  · intro h
    obtain ⟨a, b, rfl⟩ := factor_iff_exists.mp h
    apply List.mem_flatMap.mpr
    refine ⟨a.length, List.mem_range.mpr (by simp only [List.length_append]; omega), List.mem_map.mpr ?_⟩
    exact ⟨v.length, List.mem_range.mpr (by simp only [List.length_append]; omega), by
      rw [List.append_assoc, List.drop_left, List.take_left]⟩

private def counterPeriod (v : Word) (p : ℕ) : Bool :=
  (List.range (v.length - p)).all fun i => v[i]? == v[i+p]?

private theorem counterPeriod_iff {v : Word} {p : ℕ} :
    counterPeriod v p = true ↔ v.HasPeriod p := by
  simp only [counterPeriod, List.all_eq_true, List.mem_range, beq_iff_eq,
    List.hasPeriod_iff_getElem?]

private def counterFree (w : Word) : Bool :=
  (counterFactors w).all fun v =>
    (List.range v.length).all fun k =>
      decide (4 * v.length < 9 * (k+1)) || !counterPeriod v (k+1)

private theorem counterFree_sound {w : Word} (h : counterFree w = true) :
    NineFourthFree w := by
  intro v hv p hp hper
  unfold counterFree at h
  by_cases ht : 4 * v.length < 9 * p
  · exact ht
  have hf : 9 * p ≤ 4 * v.length := by omega
  exfalso
  have hk : p-1 < v.length := by omega
  have hs := List.all_eq_true.mp (List.all_eq_true.mp h _ (counterFactors_iff.mpr hv))
    (p-1) (List.mem_range.mpr hk)
  rw [show p - 1 + 1 = p by omega, counterPeriod_iff.mpr hper] at hs
  simp [not_lt.mpr hf] at hs

private def counterPalindromes (w : Word) : Finset Word :=
  ((counterFactors w).filter fun v => v.reverse == v).toFinset

private theorem counterPalindromes_iff {w v : Word} :
    v ∈ counterPalindromes w ↔ v ∈ PalindromicFactors w := by
  simp [counterPalindromes, counterFactors_iff, IsPalindrome]

private theorem counterPalindromes_sound {w : Word} (h : (counterPalindromes w).card ≤ 6) :
    AtMostSixPalindromes w := by
  apply AtMostSixPalindromes.iff_ncard_le.mpr
  have he : PalindromicFactors w = ↑(counterPalindromes w) := by
    ext v
    exact counterPalindromes_iff.symm
  rwa [he, Set.ncard_coe_finset]

private def counterRoots (w : Word) : Finset ℕ :=
  (((counterFactors w).filter fun v =>
    let n := v.length / 2
    decide (0 < n) && (v.take n == v.drop n)).map (fun v => v.length / 2)).toFinset

private theorem counterRoots_iff {w : Word} {n : ℕ} :
    n ∈ counterRoots w ↔ ∃ u, HasSquareRoot w u ∧ u.length = n := by
  simp only [counterRoots, List.mem_toFinset, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, counterFactors_iff]
  constructor
  · rintro ⟨v, ⟨hv, hn, hs⟩, rfl⟩
    let k := v.length / 2
    have hlen : (v.take k).length = k :=
      List.length_take_of_le (by dsimp [k]; omega)
    have he : v.take k ++ v.take k = v := calc
      _ = v.take k ++ v.drop k := congrArg (List.append (v.take k)) hs
      _ = v := List.take_append_drop _ _
    have hp : 0 < (v.take k).length := by rw [hlen]; exact hn
    exact ⟨v.take k, ⟨List.length_pos_iff.mp hp, by simpa only [he] using hv⟩, hlen⟩
  · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
    have hhalf : (u ++ u).length / 2 = u.length := by
      simp only [List.length_append]
      omega
    refine ⟨u ++ u, ⟨hu, ?_⟩, hhalf⟩
    rw [hhalf, List.take_left, List.drop_left]
    exact ⟨List.length_pos_iff.mpr hne, rfl⟩

/-- The literal obstruction to every threshold below ten. -/
def W9 : Word := [0,1,0,1,2,0,1,0,1]

/-- The literal obstruction to every coefficient below twenty-one at threshold ten. -/
def W20 : Word := [0,0,1,2,0,0,1,2,2,0,1,2,0,0,1,2,2,0,0,1]

@[simp] theorem w9_length : W9.length = 9 := rfl
@[simp] theorem w20_length : W20.length = 20 := rfl

theorem w9_free : NineFourthFree W9 := counterFree_sound (by decide)
theorem w20_free : NineFourthFree W20 := counterFree_sound (by decide)

private def w9Palindromes : Finset Word := {[], [0], [1], [2], [0,1,0], [1,0,1]}
private def w20Palindromes : Finset Word := {[], [0], [1], [2], [0,0], [2,2]}

theorem w9_palindrome_catalogue :
    PalindromicFactors W9 = (↑({[], [0], [1], [2], [0,1,0], [1,0,1]} : Finset Word) : Set Word) := by
  have hc : counterPalindromes W9 = w9Palindromes := by decide
  ext v
  rw [← counterPalindromes_iff, hc] <;> (rfl)

theorem w20_palindrome_catalogue :
    PalindromicFactors W20 = (↑({[], [0], [1], [2], [0,0], [2,2]} : Finset Word) : Set Word) := by
  have hc : counterPalindromes W20 = w20Palindromes := by decide
  ext v
  rw [← counterPalindromes_iff, hc] <;> (rfl)

theorem w9_six : AtMostSixPalindromes W9 := counterPalindromes_sound (by decide)
theorem w20_six : AtMostSixPalindromes W20 := counterPalindromes_sound (by decide)

theorem w9_square_catalogue (n : ℕ) : (∃ u, HasSquareRoot W9 u ∧ u.length = n) ↔ n = 2 := by
  have h : counterRoots W9 = {2} := by decide
  rw [← counterRoots_iff, h, Finset.mem_singleton]

theorem w20_square_catalogue (n : ℕ) :
    (∃ u, HasSquareRoot W20 u ∧ u.length = n) ↔ n = 1 ∨ n = 4 ∨ n = 8 := by
  have h : counterRoots W20 = {1,4,8} := by decide
  rw [← counterRoots_iff, h]
  simp

theorem w9_square_root_length {u : Word} (hu : HasSquareRoot W9 u) : u.length = 2 :=
  (w9_square_catalogue _).mp ⟨u, hu, rfl⟩

theorem rootLength_ne_two (s : ℕ) : rootLength s ≠ 2 := by
  cases s with
  | zero => decide
  | succ s =>
    have h := rootLength_strictMono.monotone (show 1 ≤ s+1 by omega)
    have h1 : rootLength 1 = 3 := by decide
    omega

theorem w20_prescribed_square_root_length {s : ℕ} {u : Word}
    (hu : HasSquareRoot W20 u) (hr : u.length = rootLength s) : u.length = 1 := by
  have hcat := (w20_square_catalogue _).mp ⟨u, hu, rfl⟩
  have hs : s < 3 := by
    by_contra! hs
    have hh := rootLength_strictMono.monotone hs
    have hh3 : rootLength 3 = 11 := by decide
    omega
  have h0 : rootLength 0 = 1 := by decide
  have h1 : rootLength 1 = 3 := by decide
  have h2 : rootLength 2 = 5 := by decide
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

theorem not_guarantee_of_le_nine (C N : ℕ) (h : N ≤ 9) : ¬ Guarantee C N := by
  intro hg
  obtain ⟨s, u, hu, hr, _⟩ := hg W9 (by simpa) w9_free w9_six
  exact rootLength_ne_two s (hr.symm.trans (w9_square_root_length hu))

theorem not_guarantee_of_le_twenty (C N : ℕ) (hC : C ≤ 20) (hN : N ≤ 20) :
    ¬ Guarantee C N := by
  intro hg
  obtain ⟨s, u, hu, hr, hb⟩ := hg W20 (by simpa) w20_free w20_six
  rw [w20_prescribed_square_root_length hu hr, Nat.mul_one, w20_length] at hb
  omega

end TernarySixPalindromes
