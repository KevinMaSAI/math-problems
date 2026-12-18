import Mathlib.Data.Fintype.Pigeonhole
import Lean.Elab.Tactic.Omega

/-! # Lasso paths in eventually periodic input -/

namespace CantorPalindrome

private theorem repeat_period {U : Type*} (u : ℕ → U) {N p : ℕ}
    (h : ∀ i ≥ N, u (i+p) = u i) (k i : ℕ) (hi : i ≥ N) :
    u (i+k*p) = u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- Repeat the segment between two equal states at positions aligned with the input period. -/
theorem periodic_labeled_path_of_loop {S U L : Type*}
    (u : ℕ → U) (start : S → Prop) (edge : U → S → S → L → Prop)
    {N p i j : ℕ} (hp : 0 < p) (hper : ∀ i ≥ N, u (i+p) = u i)
    (s : ℕ → S) (l : ℕ → L) (h0 : start (s 0))
    (hs : ∀ i, edge (u i) (s i) (s (i+1)) (l i))
    (hij : i < j) (he : s (N+i*p) = s (N+j*p)) :
    ∃ s' : ℕ → S, ∃ l' : ℕ → L, start (s' 0) ∧
      (∀ i, edge (u i) (s' i) (s' (i+1)) (l' i)) ∧
      ∃ B C : ℕ, 0 < C ∧ ∀ i ≥ B, s' (i+C) = s' i ∧ l' (i+C) = l' i := by
  let B := N+i*p
  let C := (j-i)*p
  have hC : 0 < C := Nat.mul_pos (by omega) hp
  have hBC : B+C = N+j*p := by
    dsimp [B, C]
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega : i ≤ j)]
  have hloop : s (B+C) = s B := by rwa [hBC, eq_comm]
  let g (k : ℕ) := if k < B then k else B+(k-B)%C
  have hg0 : g 0 = 0 := by
    by_cases hb : 0 < B
    · simp [g, hb]
    · have : B = 0 := by omega
      simp [g, this]
  have hgper (k : ℕ) (hk : k ≥ B) : g (k+C) = g k := by
    have heq : k+C-B = k-B+C := by omega
    simp [g, Nat.not_lt.mpr hk, Nat.not_lt.mpr (by omega : B ≤ k+C), heq]
  have hu' (k : ℕ) : u (g k) = u k := by
    by_cases hk : k < B
    · simp [g, hk]
    have hBg : B ≤ g k := by simp [g, hk]
    have hNB : N ≤ B := by simp [B]
    have hkdecomp : g k + ((k-B)/C * (j-i))*p = k := by
      have hdiv := Nat.mod_add_div (k-B) C
      rw [Nat.mul_assoc, ← show C = (j-i)*p from rfl, Nat.mul_comm ((k-B)/C) C]
      simp only [g, ite_eq_right hk]
      omega
    simpa only [hkdecomp] using
      (repeat_period u hper (((k-B)/C)*(j-i)) (g k) (Nat.le_trans hNB hBg)).symm
  have hsg (k : ℕ) : s (g (k+1)) = s (g k+1) := by
    by_cases hk : k < B
    · by_cases hk' : k+1 < B
      · simp [g, hk, hk']
      have heq : k+1=B := by omega
      simp [g, hk, heq]
    have hk' : ¬ k+1<B := by omega
    have heq : k+1-B = k-B+1 := by omega
    simp only [g, ite_eq_right hk, ite_eq_right hk', heq]
    have hlt := Nat.mod_lt (k-B) hC
    rw [← Nat.mod_add_mod (k-B) C 1]
    by_cases hl : (k-B)%C+1<C
    · rw [Nat.mod_eq_of_lt hl]
      exact congrArg s (Nat.add_assoc B ((k-B)%C) 1).symm
    have hEq : (k-B)%C+1=C := by omega
    have hr : B + (k-B)%C + 1 = B+C := by omega
    rw [hEq, Nat.mod_self, Nat.add_zero, hr]
    exact hloop.symm
  refine ⟨s ∘ g, l ∘ g, ?_, ?_, B, C, hC, ?_⟩
  · simpa [hg0] using h0
  · intro k
    simpa only [Function.comp_apply, hsg, hu'] using hs (g k)
  · intro k hk
    simp [Function.comp_apply, hgper k hk]

/-- A path reading an eventually periodic stream can be replaced by a lasso.
The repeated block preserves both the state sequence and the labels of its edges. -/
theorem exists_periodic_labeled_path {S U L : Type*} [Finite S]
    (u : ℕ → U) (start : S → Prop) (edge : U → S → S → L → Prop)
    (hu : ∃ N p : ℕ, 0 < p ∧ ∀ i ≥ N, u (i+p) = u i)
    (s : ℕ → S) (l : ℕ → L) (h0 : start (s 0))
    (hs : ∀ i, edge (u i) (s i) (s (i+1)) (l i)) :
    ∃ s' : ℕ → S, ∃ l' : ℕ → L, start (s' 0) ∧
      (∀ i, edge (u i) (s' i) (s' (i+1)) (l' i)) ∧
      ∃ B C : ℕ, 0 < C ∧ ∀ i ≥ B, s' (i+C) = s' i ∧ l' (i+C) = l' i := by
  obtain ⟨N, p, hp, hper⟩ := hu
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => s (N+j*p))
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact periodic_labeled_path_of_loop u start edge hp hper s l h0 hs h he
  · exact periodic_labeled_path_of_loop u start edge hp hper s l h0 hs h he.symm

end CantorPalindrome
