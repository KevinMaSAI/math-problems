import Mathlib.Order.KonigLemma
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-! # Compatible paths through finite levels -/

namespace CantorPalindrome

private def History {S : Type*} (start : S → Prop) (edge : ℕ → S → S → Prop)
    (n : ℕ) :=
  {f : Fin (n + 1) → S // start (f 0) ∧
    ∀ i (hi : i < n), edge i (f ⟨i, by omega⟩) (f ⟨i+1, by omega⟩)}

private def History.restrict {S : Type*} {start : S → Prop} {edge : ℕ → S → S → Prop}
    {n m : ℕ} (h : n ≤ m) (f : History start edge m) : History start edge n :=
  ⟨fun i => f.val (Fin.castLE (Nat.succ_le_succ h) i),
    f.property.1, fun i hi => f.property.2 i (by omega)⟩

/-- Compatible restriction of finite histories gives a coherent infinite path. -/
theorem exists_infinite_path {S : Type*} [Finite S] (start : S → Prop)
    (edge : ℕ → S → S → Prop)
    (h : ∀ n : ℕ, ∃ f : ℕ → S, start (f 0) ∧ ∀ i < n, edge i (f i) (f (i+1))) :
    ∃ f : ℕ → S, start (f 0) ∧ ∀ i, edge i (f i) (f (i+1)) := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ (n : ℕ) : Finite (History start edge n) := by
    unfold History
    infer_instance
  let _ (n : ℕ) : Nonempty (History start edge n) := by
    obtain ⟨f, h0, hf⟩ := h n
    exact ⟨⟨fun i => f i.val, h0, hf⟩⟩
  obtain ⟨H, hH⟩ := exists_seq_forall_proj_of_forall_finite
    (fun {_ _} hij => History.restrict (start := start) (edge := edge) hij)
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  let f : ℕ → S := fun i => (H i).val ⟨i, by omega⟩
  refine ⟨f, (H 0).property.1, fun i => ?_⟩
  have he := congrArg (fun g : History start edge i => g.val ⟨i, by omega⟩)
    (hH (Nat.le_succ i))
  change (H (i+1)).val ⟨i, by omega⟩ = f i at he
  rw [← he]
  exact (H (i+1)).property.2 i (by omega)

end CantorPalindrome
