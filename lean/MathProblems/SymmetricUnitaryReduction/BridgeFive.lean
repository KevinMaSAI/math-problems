import MathProblems.SymmetricUnitaryReduction.Orthogonality
import MathProblems.SymmetricUnitaryFive.Verification

/-! Comparison of the general chirp–circulant orbit with the existing
dimension-five construction. No dependency is added to the earlier proof. -/

open scoped BigOperators

namespace SymmetricUnitaryReduction

noncomputable section

local notation "ω₅" => SymmetricUnitaryFive.omega

/-- The canonical equivalence used to compare the entry indices. -/
def fin5ZMod : Fin 5 ≃ ZMod 5 := (ZMod.finEquiv 5).toEquiv

/-- The existing seed-major ordering, followed by the canonical shift equivalence. -/
def bridgeIndexFive : Fin 15 ≃ Fin 3 × ZMod 5 :=
  (Equiv.ofBijective SymmetricUnitaryFive.orbitIndex
    ⟨SymmetricUnitaryFive.orbitIndex_injective,
      SymmetricUnitaryFive.orbitIndex_surjective⟩).trans
    ((Equiv.refl (Fin 3)).prodCongr fin5ZMod)

private theorem fin5ZMod_cast (a : Fin 5) : (a.val : ZMod 5) = fin5ZMod a :=
  ZMod.natCast_zmod_val (fin5ZMod a)

private theorem chi_five_one : chi (1 : ZMod 5) = ω₅ := by
  change ZMod.stdAddChar (1 : ZMod 5) = _
  calc
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (5 : ℕ)) := by
      simpa using ZMod.stdAddChar_coe (N := 5) (1 : ℤ)
    _ = _ := by
      unfold SymmetricUnitaryFive.omega
      congr 1
      push_cast
      ring

private theorem chi_five_nat (k : ℕ) : chi (k : ZMod 5) = ω₅ ^ k := by
  induction k with
  | zero => simp [chi_zero]
  | succ k ih => rw [Nat.cast_succ, chi_add, ih, chi_five_one, pow_succ]

/-- The chirp list used by the old development. -/
def chirpFive (r : Fin 3) : ZMod 5 :=
  if r = 0 then 0 else if r = 1 then 2 else 3

/-- The three exact spectra, with frequencies now indexed by ZMod 5. -/
def spectraFive (r : Fin 3) (l : ZMod 5) : ℂ :=
  if r = 0 then
    if l = 0 then SymmetricUnitaryFive.vValue else 1
  else SymmetricUnitaryFive.spectrum (decide (r ≠ 1)) (fin5ZMod.symm l)

private theorem cyclicDiff_five (a b : Fin 5) :
    (SymmetricUnitaryFive.cyclicDiff a b : ZMod 5) = fin5ZMod b - fin5ZMod a := by
  unfold SymmetricUnitaryFive.cyclicDiff
  have ha : a.val ≤ b.val + 5 := by have := a.isLt; omega
  rw [ZMod.natCast_mod, Nat.cast_sub ha, Nat.cast_add, fin5ZMod_cast b, fin5ZMod_cast a]
  change fin5ZMod b + (5 : ZMod 5) - fin5ZMod a = _
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5, add_zero]

private theorem coeff_five_zero (d : ZMod 5) :
    coeff (spectraFive 0) d =
      (if d = 0 then 1 else 0) + (SymmetricUnitaryFive.vValue - 1) / 5 := by
  have hs : (∑ l : ZMod 5, chi (l * d)) = if d = 0 then (5 : ℂ) else 0 := by
    calc
      _ = ∑ l : ZMod 5, chi (d * l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_comm l d]
      _ = _ := by simpa only [Nat.cast_ofNat] using sum_chi d
  have hf (l : ZMod 5) :
      spectraFive 0 l * chi (l * d) =
        chi (l * d) + if l = 0 then SymmetricUnitaryFive.vValue - 1 else 0 := by
    by_cases hl : l = 0
    · rw [hl]
      simp [spectraFive, chi_zero]
    · simp [spectraFive, hl]
  simp only [coeff, hf, Finset.sum_add_distrib, hs, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  split <;> push_cast <;> ring

private theorem coeff_five_other {r : Fin 3} (hr : r ≠ 0) (a b : Fin 5) :
    coeff (spectraFive r) (fin5ZMod b - fin5ZMod a) =
      SymmetricUnitaryFive.fourierCoefficient (decide (r ≠ 1))
        (SymmetricUnitaryFive.cyclicDiff a b) := by
  let d := SymmetricUnitaryFive.cyclicDiff a b
  change
    (5 : ℂ)⁻¹ * (∑ l : ZMod 5, spectraFive r l * chi (l * (fin5ZMod b - fin5ZMod a))) =
      (∑ j : Fin 5, SymmetricUnitaryFive.spectrum (decide (r ≠ 1)) j *
        ω₅ ^ (j.val * d)) / 5
  rw [← fin5ZMod.sum_comp
      (fun l => spectraFive r l * chi (l * (fin5ZMod b - fin5ZMod a))),
    div_eq_mul_inv, mul_comm _ ((5 : ℂ)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spectraFive, ite_eq_right hr, Equiv.symm_apply_apply, ← cyclicDiff_five,
    ← fin5ZMod_cast j, ← Nat.cast_mul, chi_five_nat]

private theorem chi_five_shift (t a b : Fin 5) :
    chi (fin5ZMod t * (fin5ZMod a + fin5ZMod b)) = ω₅ ^ (t.val * (a.val + b.val)) := by
  rw [← fin5ZMod_cast t, ← fin5ZMod_cast a, ← fin5ZMod_cast b, ← Nat.cast_add,
    ← Nat.cast_mul, chi_five_nat]

private theorem chi_five_chirp {r : Fin 3} (hr : r ≠ 0) (a b : Fin 5) :
    chi (chirpFive r * (fin5ZMod a ^ 2 + fin5ZMod b ^ 2)) =
      ω₅ ^ ((if r = 1 then 2 else 3) * (a.val ^ 2 + b.val ^ 2)) := by
  have hc : chirpFive r = (((if r = 1 then 2 else 3) : ℕ) : ZMod 5) := by
    by_cases h : r = 1 <;> simp [chirpFive, hr, h]
  rw [hc, ← fin5ZMod_cast a, ← fin5ZMod_cast b, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Nat.cast_add, ← Nat.cast_mul, chi_five_nat]

/-- Exact entrywise agreement with the independently verified dimension-five family. -/
theorem mat_five_entry_agrees (i : Fin 15) (a b : Fin 5) :
    mat (chirpFive (bridgeIndexFive i).1) (spectraFive (bridgeIndexFive i).1)
      (bridgeIndexFive i).2 (fin5ZMod a) (fin5ZMod b) =
      SymmetricUnitaryFive.explicitMatrices i a b := by
  let r := (SymmetricUnitaryFive.orbitIndex i).1
  let t := (SymmetricUnitaryFive.orbitIndex i).2
  change
    chi (fin5ZMod t * (fin5ZMod a + fin5ZMod b)) *
      chi (chirpFive r * (fin5ZMod a ^ 2 + fin5ZMod b ^ 2)) *
      coeff (spectraFive r) (fin5ZMod b - fin5ZMod a) =
    ω₅ ^ (t.val * (a.val + b.val)) * SymmetricUnitaryFive.seed r a b
  rw [chi_five_shift, SymmetricUnitaryFive.seed]
  by_cases hr : r = 0
  · rw [hr, ite_eq_left rfl, coeff_five_zero]
    have hd : fin5ZMod b - fin5ZMod a = 0 ↔ a = b := by
      rw [sub_eq_zero, fin5ZMod.injective.eq_iff, eq_comm]
    simp [chirpFive, chi_zero, hd]
  · rw [ite_eq_right hr, chi_five_chirp hr, coeff_five_other hr, mul_assoc]

/-- The Hilbert–Schmidt pairing is unchanged by the canonical entry reindexing. -/
theorem hs_five_agrees (i j : Fin 15) :
    hs (family (n := 5) chirpFive spectraFive (bridgeIndexFive i))
      (family (n := 5) chirpFive spectraFive (bridgeIndexFive j)) =
      Matrix.trace (SymmetricUnitaryFive.explicitMatrices i *
        (SymmetricUnitaryFive.explicitMatrices j).conjTranspose) := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← fin5ZMod.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← fin5ZMod.sum_comp]
  simp only [family, mat_five_entry_agrees]

/-- Pairwise Hilbert–Schmidt orthogonality, transported from the existing certificate. -/
theorem family_five_pairwise : PairwiseHS (family (n := 5) chirpFive spectraFive) := by
  intro p p' h
  obtain ⟨i, rfl⟩ := bridgeIndexFive.surjective p
  obtain ⟨j, rfl⟩ := bridgeIndexFive.surjective p'
  have hij : i ≠ j := fun he => h (congrArg bridgeIndexFive he)
  rw [hs_five_agrees, SymmetricUnitaryFive.explicit_gram, ite_eq_right hij]

/-- The old trace certificate implies the new scalar zero conditions at n = 5. -/
theorem scalar_five_zero {i j : Fin 3} (hij : i ≠ j) :
    scalar (q 5) (chirpFive i) (chirpFive j) (spectraFive i) (spectraFive j) = 0 := by
  exact scalar_of_pairwise (n := 5) (ι := Fin 3) (q 5) (by decide)
    chirpFive spectraFive family_five_pairwise hij

end

end SymmetricUnitaryReduction
