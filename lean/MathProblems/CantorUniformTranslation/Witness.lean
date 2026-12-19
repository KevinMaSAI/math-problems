import MathProblems.CantorUniformTranslation.Period
import Mathlib.NumberTheory.Real.Irrational

/-! Explicit fixed-shift attainment via a verified prefix and its nonzero perturbation margin. -/

namespace CantorUniformTranslation

open CantorPalindrome

set_option maxRecDepth 20000

/-- The supplied length-238 ternary prefix value, including 94 leading zeros. -/
def witnessNumerator : ℕ :=
  377347508892230657405523625997162751151155098949927458347486269313056

/-- The translated length-238 prefix value, rounded down. -/
def translatedPrefix : ℕ :=
  295523936814969438014218364360527970887036171614153692875618620976991291289543413393883186778098707758048181281970

private def blockDigit (m width j : ℕ) : Digit :=
  ⟨m / 3^(width-1-j) % 3, Nat.mod_lt _ (by decide)⟩

def witnessPrefix (j : ℕ) : Digit :=
  if j < 238 then blockDigit witnessNumerator 238 j else 0

private theorem witnessPrefix_checked : ∀ j : Fin 238, witnessPrefix j ≠ 1 := by
  decide +kernel

theorem witnessPrefix_ne_one (j : ℕ) : witnessPrefix j ≠ 1 := by
  by_cases hj : j < 238
  · exact witnessPrefix_checked ⟨j, hj⟩
  · simp [witnessPrefix, hj]

theorem witnessPrefix_value : prefixValue witnessPrefix 240 = 9 * witnessNumerator := by
  decide +kernel

private theorem translatedPalindrome_checked :
    ∀ j : Fin 145, blockDigit translatedPrefix 238 (93+j.val) =
      blockDigit translatedPrefix 238 (93+(145-1-j.val)) := by
  decide +kernel

/-- Append any ternary tail after the fixed prefix and two zero digits. -/
def witnessExtension (a : TernaryWord) (j : ℕ) : Digit :=
  if j < 240 then witnessPrefix j else a (j-240)

private theorem prefix_congr {a b : TernaryWord} {n : ℕ}
    (h : ∀ j < n, a j = b j) : prefixValue a n = prefixValue b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixValue, prefixValue, h n (by omega), ih (fun j hj => h j (by omega))]

theorem witnessExtension_value (a : TernaryWord) :
    Real.ofDigits (witnessExtension a) =
      (witnessNumerator : ℝ) / 3^238 + Real.ofDigits a / 3^240 := by
  have hprefix : prefixValue (witnessExtension a) 240 = prefixValue witnessPrefix 240 :=
    prefix_congr fun j hj => by simp [witnessExtension, hj]
  have htail : (fun j => witnessExtension a (j+240)) = a := by
    funext j
    simp [witnessExtension, show ¬ j+240 < 240 by omega]
  have h := scaled_ofDigits (witnessExtension a) 240
  rw [hprefix, witnessPrefix_value, htail, Nat.cast_mul, Nat.cast_ofNat] at h
  have hpow : (3 : ℝ)^240 = 9 * (3 : ℝ)^238 := by
    rw [show (240 : ℕ) = 2 + 238 by decide, pow_add]
    norm_num
  apply mul_right_cancel₀ (by positivity : (3 : ℝ)^240 ≠ 0)
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  have ha : (witnessNumerator : ℝ) / 3^238 * 3^240 = 9 * (witnessNumerator : ℝ) := by
    rw [hpow, mul_left_comm, div_mul_cancel₀ _ (by positivity)]
  rw [ha]
  simpa only [mul_comm] using h

theorem witnessExtension_cantor {a : TernaryWord} (ha : ∀ j, a j ≠ 1) :
    Real.ofDigits (witnessExtension a) ∈ cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  refine ⟨witnessExtension a, ?_, rfl⟩
  intro j
  unfold witnessExtension
  split
  · exact witnessPrefix_ne_one j
  · exact ha _

private theorem floorBlockDigits {x : ℝ} (hx : 0 ≤ x) {n j m : ℕ}
    (hj : j < n) (hm : ⌊x * (3 : ℝ)^n⌋₊ = m) :
    ternaryDigits x j = blockDigit m n j := by
  let d : ℕ := 3^(n-1-j)
  have hd0 : d ≠ 0 := by dsimp [d]; positivity
  have hd : x * (3 : ℝ)^n = (x * (3 : ℝ)^(j+1)) * (d : ℝ) := by
    have he : j+1+(n-1-j) = n := by omega
    calc
      x * (3 : ℝ)^n = x * (3 : ℝ)^(j+1+(n-1-j)) := by rw [he]
      _ = (x * (3 : ℝ)^(j+1)) * (d : ℝ) := by
        simp only [d, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc]
  have hf := Nat.mul_cast_floor_div_cancel hd0 (x * (3:ℝ)^(j+1))
  rw [← hd, hm] at hf
  have hs : x * (3:ℝ)^(j+1) =
      Int.fract x * (3:ℝ)^(j+1) + (⌊x⌋₊ * (3:ℕ)^(j+1) : ℕ) := by
    simp only [Int.fract, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      natCast_floor_eq_intCast_floor hx]
    ring
  rw [hs, Nat.floor_add_natCast (by positivity)] at hf
  apply Fin.ext
  change ⌊Int.fract x * (3 : ℝ) ^ (j+1)⌋₊ % 3 = (m / d) % 3
  rw [hf, pow_succ (3 : ℕ) j, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

private theorem translatedPrefix_bounds :
    (translatedPrefix : ℝ) ≤ (witnessNumerator : ℝ) + 3^238 * (translation : ℝ) ∧
    (witnessNumerator : ℝ) + 3^238 * (translation : ℝ) + 1/9 < (translatedPrefix : ℝ) + 1 := by
  rw [translation_reduced]
  push_cast
  norm_num [translatedPrefix, witnessNumerator]

private theorem translatedExtension_floor (a : TernaryWord) :
    ⌊(Real.ofDigits (witnessExtension a) + (translation : ℝ)) * (3 : ℝ)^238⌋₊ =
      translatedPrefix := by
  have hp : (0 : ℝ) < 3^238 := by positivity
  have ht : 0 ≤ (translation : ℝ) := by exact_mod_cast translation_pos.le
  have h0 : 0 ≤ Real.ofDigits (witnessExtension a) + (translation : ℝ) :=
    add_nonneg (Real.ofDigits_nonneg _) ht
  apply (Nat.floor_eq_iff (mul_nonneg h0 hp.le)).2
  rw [witnessExtension_value]
  have hmul : Real.ofDigits a / (3 : ℝ)^240 * (3:ℝ)^238 = Real.ofDigits a / 9 := by
    rw [show (240 : ℕ) = 2 + 238 by decide, pow_add, show (3 : ℝ)^2 = 9 by norm_num]
    field_simp [hp.ne']
  have he : ((witnessNumerator : ℝ) / 3^238 + Real.ofDigits a / 3^240 +
      (translation : ℝ)) * (3 : ℝ)^238 =
      (witnessNumerator : ℝ) + 3^238 * (translation : ℝ) + Real.ofDigits a / 9 := by
    rw [add_mul, add_mul, div_mul_cancel₀ _ hp.ne', hmul]
    ring
  rw [he]
  have hlo := Real.ofDigits_nonneg a
  have hhi := Real.ofDigits_le_one a
  obtain ⟨h1,h2⟩ := translatedPrefix_bounds
  constructor
  · exact h1.trans (le_add_of_nonneg_right (div_nonneg hlo (by norm_num)))
  · calc
      _ ≤ (witnessNumerator : ℝ) + 3^238 * (translation : ℝ) + 1/9 := by gcongr
      _ < _ := h2

/-- Every extension tail gives the same palindrome at phase 93. -/
theorem witnessExtension_palindrome (a : TernaryWord) :
    PalindromeAt (ternaryDigits (Real.ofDigits (witnessExtension a) + (translation : ℝ))) 93 145 := by
  intro j hj
  have h0 : 0 ≤ Real.ofDigits (witnessExtension a) + (translation : ℝ) :=
    add_nonneg (Real.ofDigits_nonneg _) (by exact_mod_cast translation_pos.le)
  have hf := translatedExtension_floor a
  rw [floorBlockDigits h0 (by omega) hf, floorBlockDigits h0 (by omega) hf]
  exact translatedPalindrome_checked ⟨j, hj⟩

/-- The exact rational Cantor witness whose translated palindrome begins at digit 93. -/
def rationalWitness : ℚ := (witnessNumerator : ℚ) / 3^238

theorem rationalWitness_attains :
    (rationalWitness : ℝ) ∈ cantorSet ∧
      PalindromeAt (ternaryDigits ((rationalWitness : ℝ) + (translation : ℝ))) 93 145 := by
  let a : TernaryWord := fun _ => 0
  have ha : Real.ofDigits a = 0 := by
    simp [Real.ofDigits, Real.ofDigitsTerm, a]
  have h : Real.ofDigits (witnessExtension a) = (rationalWitness : ℝ) := by
    rw [witnessExtension_value, ha]
    simp [rationalWitness]
  rw [← h]
  exact ⟨witnessExtension_cantor (ha := fun _ => by decide), witnessExtension_palindrome a⟩

theorem exists_rational_attainment :
    ∃ x : ℚ, (x : ℝ) ∈ cantorSet ∧
      PalindromeAt (ternaryDigits ((x : ℝ) + (translation : ℝ))) 93 145 :=
  ⟨rationalWitness, rationalWitness_attains⟩

theorem exists_cantor_irrational : ∃ z : ℝ, z ∈ cantorSet ∧ Irrational z := by
  classical
  by_contra h
  have hsub : cantorSet ⊆ Set.range ((↑) : ℚ → ℝ) := by
    intro z hz
    by_contra hz'
    exact h ⟨z, hz, hz'⟩
  have hc : Countable cantorSet := (Set.countable_range ((↑) : ℚ → ℝ)).mono hsub
  have hcount : Countable (ℕ → Bool) :=
    @Countable.of_equiv (ℕ → Bool) cantorSet hc cantorSetEquivNatToBool
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hcount
  obtain ⟨n, hn⟩ := hf (fun i => !(f i i))
  exact (Bool.eq_not_self _).mp (congrFun hn n)

theorem exists_irrational_attainment :
    ∃ x : ℝ, x ∈ cantorSet ∧ Irrational x ∧
      PalindromeAt (ternaryDigits (x + (translation : ℝ))) 93 145 := by
  obtain ⟨z,hz,hzi⟩ := exists_cantor_irrational
  rw [cantorSet_eq_zero_two_ofDigits] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  refine ⟨Real.ofDigits (witnessExtension a), witnessExtension_cantor ha, ?_,
    witnessExtension_palindrome a⟩
  rw [witnessExtension_value]
  have hn : (3:ℚ)^240 ≠ 0 := by positivity
  let q : ℚ := (witnessNumerator : ℚ) / 3^238
  have hcast : (q : ℝ) = (witnessNumerator : ℝ) / 3^238 := by simp [q]
  rw [← hcast, irrational_ratCast_add_iff]
  have h := irrational_div_ratCast_iff.mpr ⟨hn, hzi⟩
  simpa using h

/-- A fixed shift has this cap at every point of the classical Cantor set. -/
def FixedShiftCap (τ : ℝ) (k : ℕ) : Prop :=
  ∀ x : ℝ, x ∈ cantorSet → PalindromeBound (ternaryDigits (x + τ)) k

theorem fixedShiftCap_iff_of_bound
    (h : FixedShiftCap (translation : ℝ) 145) (k : ℕ) :
    FixedShiftCap (translation : ℝ) k ↔ 145 ≤ k := by
  constructor
  · intro hk
    obtain ⟨x,hx,hpal⟩ := exists_rational_attainment
    exact hk (x : ℝ) hx 93 145 hpal
  · intro hk x hx s L hp
    exact (h x hx s L hp).trans hk


end CantorUniformTranslation
