import MathProblems

open SymmetricUnitaryFive

noncomputable section

namespace ExternalCheck

abbrev Matrix5 := Matrix (Fin 5) (Fin 5) ℂ

def Target (M : Fin 15 → Matrix5) : Prop :=
    (∀ i, (M i).transpose = M i) ∧
    (∀ i, M i * (M i).conjTranspose = 1) ∧
    (∀ i, (M i).conjTranspose * M i = 1) ∧
    (∀ i j, Matrix.trace (M i * (M j).conjTranspose) =
      if i = j then (5 : ℂ) else 0) ∧
    LinearIndependent ℂ M ∧
    (∀ A : Matrix5, A ∈ Submodule.span ℂ (Set.range M) ↔ A.transpose = A)

theorem explicit_target : Target explicitMatrices :=
  explicit_symmetric_unitary_orthogonal_basis_five

theorem existential_target : ∃ M : Fin 15 → Matrix5, Target M :=
  exists_symmetric_unitary_orthogonal_basis_five

example : Module.Basis (Fin 15) ℂ symmetricSubmoduleFive := explicitBasisFive
example (i : Fin 15) : (explicitBasisFive i : Matrix5) = explicitMatrices i :=
  explicitBasisFive_apply i

#print axioms explicit_target
#print axioms existential_target

end ExternalCheck

namespace ExternalCantorCheck

def SymmetricFactor (d : ℕ → Fin 3) (s L : ℕ) : Prop :=
  ∀ i : ℕ, i < L → d (s + i) = d (s + (L - 1 - i))

def RealTarget (k : ℕ) : Prop :=
  ∀ t : ℝ, ∃ x ∈ cantorSet, ∀ s L : ℕ,
    SymmetricFactor (Real.digits (Int.fract (x + t)) 3) s L → L ≤ k

theorem real_target : RealTarget 4 :=
  CantorPalindrome.universal_cap_four

theorem rational_target (t : ℚ) :
    ∃ x : ℚ, (x : ℝ) ∈ cantorSet ∧ ∀ s L : ℕ,
      SymmetricFactor (Real.digits (Int.fract ((x + t : ℚ) : ℝ)) 3) s L → L ≤ 4 := by
  obtain ⟨x, hx, hb⟩ := CantorPalindrome.rational_witness_cap_four t
  refine ⟨x, hx, ?_⟩
  rw [Rat.cast_add]
  exact hb

theorem obstruction_target (x : ℝ) (hx : x ∈ cantorSet) :
    ∃ s L : ℕ, (L = 4 ∨ L = 5) ∧ s + L ≤ 13 ∧
      SymmetricFactor (Real.digits (Int.fract (x + 1 / (3 : ℝ)^13)) 3) s L :=
  CantorPalindrome.sharp_obstruction x hx

theorem optimality_target (k : ℕ) : RealTarget k ↔ 4 ≤ k :=
  CantorPalindrome.universal_cap_iff k

theorem least_target : IsLeast {k : ℕ | RealTarget k} 4 :=
  CantorPalindrome.sharp_palindrome_cap

#print axioms real_target
#print axioms rational_target
#print axioms obstruction_target
#print axioms optimality_target
#print axioms least_target

end ExternalCantorCheck

namespace ExternalParkingCheck

open ParkingFunctions

/-- Cardinalities are counted using finite preference functions and the
    sorted rearrangement criterion in the independent reference definitions. -/
theorem full_target {n : ℕ} (hpos : 1 ≤ n) (w : List Sign) (hw : w.length = n-1) :
    (∀ u : List Sign, u.length = n-1 → Reference.size n u ≤ Reference.size n w) ↔
      (n = 1 ∧ w = []) ∨ n = 2 ∨
      (3 ≤ n ∧ Odd n ∧ w = alt .A (n-1)) ∨
      (4 ≤ n ∧ Even n ∧ (w = alt .A (n-1) ∨ w = alt .D (n-1))) :=
  (Reference.maximizes_iff n w).trans (maximizing_encoding_iff hpos w hw)

theorem size_one : Reference.size 1 [] = 1 := by
  rw [Reference.size_eq_classSize]
  exact class_one_empty

theorem size_two :
    Reference.size 2 [.A] = 1 ∧ Reference.size 2 [.D] = 1 ∧ Reference.size 2 [.T] = 1 := by
  simp only [Reference.size_eq_classSize, class_two_ascent, class_two_descent, class_two_tie,
    and_self]

theorem maximum_target {n : ℕ} (hn : 1 ≤ n) :
    maximumClassSize n = Reference.size n (alt .A (n-1)) := by
  rw [Reference.size_eq_classSize, maximum_value hn]

#print axioms full_target
#print axioms size_one
#print axioms size_two
#print axioms maximum_target

end ExternalParkingCheck

namespace ExternalCantorUniformCheck

theorem exact_rational :
    CantorUniformTranslation.translation =
      (23223208152359091504477475052541746828018230294123596327740476038093 : ℚ) /
       28196043669800866706653008874538686494930125010647993736868191228604 := by
  exact CantorUniformTranslation.translation_reduced

theorem uniform_target :
    ∃ τ : ℚ, ∀ x : ℝ, x ∈ cantorSet → Irrational x →
      ∀ s L : ℕ,
        (∀ j : ℕ, j < L →
          Real.digits (Int.fract (x + (τ : ℝ))) 3 (s + j) =
          Real.digits (Int.fract (x + (τ : ℝ))) 3 (s + (L - 1 - j))) →
        L ≤ 145 :=
  CantorUniformTranslation.exists_uniform_rational_translation

theorem explicit_all_target (x : ℝ) (hx : x ∈ cantorSet) (s L : ℕ)
    (h : ∀ j : ℕ, j < L →
      Real.digits (Int.fract (x + (CantorUniformTranslation.translation : ℝ))) 3 (s + j) =
      Real.digits (Int.fract (x + (CantorUniformTranslation.translation : ℝ))) 3 (s + (L - 1 - j))) :
    L ≤ 145 :=
  CantorUniformTranslation.explicit_uniform_cap_145_all x hx s L h

#print axioms exact_rational
#print axioms uniform_target
#print axioms explicit_all_target

end ExternalCantorUniformCheck

namespace ExternalCantorUniformCheck

theorem rational_attainment_target :
    ∃ x : ℚ, (x : ℝ) ∈ cantorSet ∧
      ∀ j : ℕ, j < 145 →
        Real.digits (Int.fract ((x : ℝ) + (CantorUniformTranslation.translation : ℝ))) 3 (93 + j) =
        Real.digits (Int.fract ((x : ℝ) + (CantorUniformTranslation.translation : ℝ))) 3
          (93 + (145 - 1 - j)) :=
  CantorUniformTranslation.exists_rational_attainment

theorem irrational_attainment_target :
    ∃ x : ℝ, x ∈ cantorSet ∧ Irrational x ∧
      ∀ j : ℕ, j < 145 →
        Real.digits (Int.fract (x + (CantorUniformTranslation.translation : ℝ))) 3 (93 + j) =
        Real.digits (Int.fract (x + (CantorUniformTranslation.translation : ℝ))) 3
          (93 + (145 - 1 - j)) :=
  CantorUniformTranslation.exists_irrational_attainment

#print axioms rational_attainment_target
#print axioms irrational_attainment_target

open ExternalCantorCheck

/-- An upper bound on every canonical fractional block of a given real number. -/
def HasCap (z : ℝ) (k : ℕ) : Prop :=
  ∀ s L : ℕ, SymmetricFactor (Real.digits (Int.fract z) 3) s L → L ≤ k

theorem all_points_optimality (k : ℕ) :
    (∀ x ∈ cantorSet, HasCap (x + (CantorUniformTranslation.translation : ℝ)) k) ↔
      145 ≤ k :=
  CantorUniformTranslation.fixed_shift_cap_iff k

theorem irrational_points_optimality (k : ℕ) :
    (∀ x ∈ cantorSet, Irrational x →
      HasCap (x + (CantorUniformTranslation.translation : ℝ)) k) ↔ 145 ≤ k :=
  CantorUniformTranslation.fixed_shift_irrational_cap_iff k

/-- This implication assumes the unbounded-palindrome assertion. -/
theorem conditional_arithmetic_target
    (h : ∀ z : ℝ, IsAlgebraic ℚ z → Irrational z → ∀ m : ℕ,
      ∃ s L : ℕ, m ≤ L ∧ SymmetricFactor (Real.digits (Int.fract z) 3) s L) :
    ¬ ∃ x : ℝ, x ∈ cantorSet ∧ IsAlgebraic ℚ x ∧ Irrational x :=
  CantorUniformTranslation.no_algebraic_irrational_cantor_of_unbounded_palindromes h

#print axioms all_points_optimality
#print axioms irrational_points_optimality
#print axioms conditional_arithmetic_target

end ExternalCantorUniformCheck

namespace ExternalTernarySixCheck

abbrev TWord := List (Fin 3)

def Contiguous (v w : TWord) : Prop :=
  ∃ p q : TWord, w = p ++ v ++ q

def PalCatalogue (w : TWord) : Set TWord :=
  {v | Contiguous v w ∧ v.reverse = v}

def WordFree (w : TWord) : Prop :=
  ∀ v, Contiguous v w → ∀ p : ℕ, 0 < p →
    (∀ i < v.length - p, v[i]? = v[i+p]?) → 4 * v.length < 9 * p

theorem empty_counts (w : TWord) : [] ∈ PalCatalogue w :=
  ⟨⟨[], w, by simp⟩, rfl⟩

theorem catalogue_agrees (w : TWord) :
    PalCatalogue w = TernarySixPalindromes.PalindromicFactors w := by
  ext v
  change (Contiguous v w ∧ v.reverse = v) ↔
    (TernarySixPalindromes.IsFactor v w ∧ v.reverse = v)
  rw [Contiguous, TernarySixPalindromes.factor_iff_exists]

theorem wordFree_agrees (w : TWord) :
    WordFree w ↔ TernarySixPalindromes.NineFourthFree w := by
  unfold WordFree TernarySixPalindromes.NineFourthFree Contiguous
  simp only [TernarySixPalindromes.factor_iff_exists, List.hasPeriod_iff_getElem?]

theorem explicit_target (w : TWord) (hw : 64 ≤ w.length)
    (hf : WordFree w) (hp : (PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) :
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧
      w.length < 128 * u.length := by
  rw [catalogue_agrees] at hp
  obtain ⟨s, u, ⟨hne, hin⟩, hlen, hlt⟩ :=
    TernarySixPalindromes.proportional_square_explicit w hw ((wordFree_agrees w).mp hf) hp
  obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
  exact ⟨s, u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
    by rw [hlen, TernarySixPalindromes.rootLength_signed], hlt⟩

theorem fixed_scale_target (s : ℕ) (w : TWord) (hw : 64 * 2^s ≤ w.length)
    (hf : WordFree w) (hp : (PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) :
    ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s := by
  rw [catalogue_agrees] at hp
  obtain ⟨u, ⟨hne, hin⟩, hlen⟩ :=
    TernarySixPalindromes.fixed_scale_64 s w hw ((wordFree_agrees w).mp hf) hp
  obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
  exact ⟨u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
    by rw [hlen, TernarySixPalindromes.rootLength_signed]⟩

/-- The exponent exactly 9/4 is excluded, rather than merely larger exponents. -/
example : ¬ WordFree ([0,1,2,0,0,1,2,0,0] : TWord) := by
  let w : TWord := [0,1,2,0,0,1,2,0,0]
  intro h
  have hf := (wordFree_agrees w).mp h
  have hp : w.HasPeriod 4 := ⟨[1,2,0,0], rfl⟩
  exact TernarySixPalindromes.NineFourthFree.not_factor_of_period hf
    (by decide) hp (by decide) (List.infix_refl w)

example : (List.range 10).map TernarySixPalindromes.rootLength =
    [1,3,5,11,21,43,85,171,341,683] := by decide

#print axioms explicit_target
#print axioms fixed_scale_target

/-- Check that the same contiguous square satisfies both the strict bound
and the signed length identity under the original hypotheses. -/
private theorem check_bound (w : TWord) (c : ℕ)
    (h : ∃ s : ℕ, ∃ u : TWord, TernarySixPalindromes.HasSquareRoot w u ∧
      u.length = TernarySixPalindromes.rootLength s ∧ w.length < c * u.length) :
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧ w.length < c * u.length := by
  obtain ⟨s, u, ⟨hne, hin⟩, hlen, hlt⟩ := h
  obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
  exact ⟨s, u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
    by rw [hlen, TernarySixPalindromes.rootLength_signed], hlt⟩

theorem bound_96_from_48 (w : TWord) (hw : 48 ≤ w.length)
    (hf : WordFree w) (hp : (PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) :
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧ w.length < 96 * u.length := by
  rw [catalogue_agrees] at hp
  exact check_bound w 96
    (TernarySixPalindromes.proportional_square_96 w hw ((wordFree_agrees w).mp hf) hp)

theorem bound_33_from_19 (w : TWord) (hw : 19 ≤ w.length)
    (hf : WordFree w) (hp : (PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) :
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧ w.length < 33 * u.length := by
  rw [catalogue_agrees] at hp
  exact check_bound w 33
    (TernarySixPalindromes.proportional_square_33 w hw ((wordFree_agrees w).mp hf) hp)

theorem positive_scales (s : ℕ) (hs : 1 ≤ s) (w : TWord) (hw : 18 * 2^s ≤ w.length + 3)
    (hf : WordFree w) (hp : (PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) :
    ∃ u : TWord, u ≠ [] ∧ (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s := by
  rw [catalogue_agrees] at hp
  obtain ⟨u, ⟨hne, hin⟩, hlen⟩ :=
    TernarySixPalindromes.fixed_scale_18_shifted s hs w hw ((wordFree_agrees w).mp hf) hp
  obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
  exact ⟨u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
    by rw [hlen, TernarySixPalindromes.rootLength_signed]⟩

#print axioms bound_96_from_48
#print axioms bound_33_from_19
#print axioms positive_scales

end ExternalTernarySixCheck

namespace ExternalTernarySixCheck

/-- Independent statement using decompositions, indexed periodicity, and signed lengths. -/
def Target (c n : ℕ) : Prop :=
  ∀ w : TWord, n ≤ w.length → WordFree w →
    ((PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) →
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧
      w.length < c * u.length

theorem target_agrees (c n : ℕ) : Target c n ↔ TernarySixPalindromes.Guarantee c n := by
  constructor
  · intro h w hw hf hp
    change (TernarySixPalindromes.PalindromicFactors w).Finite ∧
      (TernarySixPalindromes.PalindromicFactors w).ncard ≤ 6 at hp
    rw [← catalogue_agrees] at hp
    obtain ⟨s, u, hne, ⟨p, q, he⟩, hlen, hlt⟩ := h w hw ((wordFree_agrees w).mpr hf) hp
    have hfactor : TernarySixPalindromes.IsFactor (u ++ u) w :=
      TernarySixPalindromes.factor_iff_exists.mpr ⟨p, q, by simpa only [List.append_assoc] using he⟩
    have hcast : (u.length : ℤ) = (TernarySixPalindromes.rootLength s : ℤ) := by
      have hr := TernarySixPalindromes.rootLength_signed s
      omega
    exact ⟨s, u, ⟨hne, hfactor⟩, by exact_mod_cast hcast, hlt⟩
  · intro h w hw hf hp
    rw [catalogue_agrees] at hp
    exact check_bound w c (h w hw ((wordFree_agrees w).mp hf) hp)

theorem optimal_integer_target (c : ℕ) : Target c 10 ↔ 21 ≤ c :=
  (target_agrees c 10).trans (TernarySixPalindromes.optimal_integer_constant c)

theorem optimal_threshold_target (n : ℕ) : Target 21 n ↔ 10 ≤ n :=
  (target_agrees 21 n).trans (TernarySixPalindromes.optimal_starting_length n)

theorem exact_33_threshold_target (n : ℕ) : Target 33 n ↔ 10 ≤ n :=
  (target_agrees 33 n).trans (TernarySixPalindromes.threshold_33_iff n)

#print axioms target_agrees
#print axioms optimal_integer_target
#print axioms optimal_threshold_target
#print axioms exact_33_threshold_target

end ExternalTernarySixCheck

namespace ExternalTernarySixCheck

def RealTarget (c : ℝ) (n : ℕ) : Prop :=
  ∀ w : TWord, n ≤ w.length → WordFree w →
    ((PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) →
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧
      (w.length : ℝ) < c * (u.length : ℝ)

theorem real_target_agrees (c : ℝ) (n : ℕ) :
    RealTarget c n ↔ TernarySixPalindromes.GuaranteeReal c n := by
  constructor
  · intro h w hw hf hp
    change (TernarySixPalindromes.PalindromicFactors w).Finite ∧
      (TernarySixPalindromes.PalindromicFactors w).ncard ≤ 6 at hp
    rw [← catalogue_agrees] at hp
    obtain ⟨s, u, hne, ⟨p, q, he⟩, hlen, hlt⟩ := h w hw ((wordFree_agrees w).mpr hf) hp
    have hfactor : TernarySixPalindromes.IsFactor (u ++ u) w :=
      TernarySixPalindromes.factor_iff_exists.mpr ⟨p, q, by simpa only [List.append_assoc] using he⟩
    have hcast : (u.length : ℤ) = (TernarySixPalindromes.rootLength s : ℤ) := by
      have hr := TernarySixPalindromes.rootLength_signed s
      omega
    exact ⟨s, u, ⟨hne, hfactor⟩, by exact_mod_cast hcast, hlt⟩
  · intro h w hw hf hp
    rw [catalogue_agrees] at hp
    obtain ⟨s, u, ⟨hne, hin⟩, hlen, hlt⟩ := h w hw ((wordFree_agrees w).mp hf) hp
    obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
    exact ⟨s, u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
      by rw [hlen, TernarySixPalindromes.rootLength_signed], hlt⟩

theorem real_coefficient_target (c : ℝ) : RealTarget c 10 ↔ 20 < c :=
  (real_target_agrees c 10).trans (TernarySixPalindromes.guarantee_real_iff c)

def ArbitraryTarget (c n : ℕ) : Prop :=
  ∀ w : TWord, n ≤ w.length → WordFree w →
    ((PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) →
    ∃ u : TWord, u ≠ [] ∧ (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧ w.length < c * u.length

theorem arbitrary_target_agrees (c n : ℕ) :
    ArbitraryTarget c n ↔ TernarySixPalindromes.ArbitraryGuarantee c n := by
  constructor
  · intro h w hw hf hp
    change (TernarySixPalindromes.PalindromicFactors w).Finite ∧
      (TernarySixPalindromes.PalindromicFactors w).ncard ≤ 6 at hp
    rw [← catalogue_agrees] at hp
    obtain ⟨u, hne, ⟨p, q, he⟩, hlt⟩ := h w hw ((wordFree_agrees w).mpr hf) hp
    have hfactor : TernarySixPalindromes.IsFactor (u ++ u) w :=
      TernarySixPalindromes.factor_iff_exists.mpr ⟨p, q, by simpa only [List.append_assoc] using he⟩
    exact ⟨u, ⟨hne, hfactor⟩, hlt⟩
  · intro h w hw hf hp
    rw [catalogue_agrees] at hp
    obtain ⟨u, ⟨hne, hin⟩, hlt⟩ := h w hw ((wordFree_agrees w).mp hf) hp
    obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
    exact ⟨u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩, hlt⟩

theorem arbitrary_threshold_target (n : ℕ) : ArbitraryTarget 21 n ↔ 8 ≤ n :=
  (arbitrary_target_agrees 21 n).trans (TernarySixPalindromes.arbitrary_guarantee_21_iff n)

#print axioms real_target_agrees
#print axioms real_coefficient_target
#print axioms arbitrary_target_agrees
#print axioms arbitrary_threshold_target

/-- Nonstrict bound on the same adjacent square whose root has the signed length. -/
def WeakTarget (c : ℕ) : Prop :=
  ∀ w : TWord, 10 ≤ w.length → WordFree w →
    ((PalCatalogue w).Finite ∧ (PalCatalogue w).ncard ≤ 6) →
    ∃ s : ℕ, ∃ u : TWord, u ≠ [] ∧
      (∃ p q : TWord, w = p ++ u ++ u ++ q) ∧
      3 * (u.length : ℤ) = 4 * (2 : ℤ)^s - (-1 : ℤ)^s ∧
      w.length ≤ c * u.length

theorem nonstrict_twenty_target : WeakTarget 20 := by
  intro w hw hf hp
  rw [catalogue_agrees] at hp
  obtain ⟨s, u, ⟨hne, hin⟩, hlen, hle⟩ :=
    TernarySixPalindromes.prescribed_square_nonstrict_20_from_10 w hw
      ((wordFree_agrees w).mp hf) hp
  obtain ⟨p, q, he⟩ := TernarySixPalindromes.factor_iff_exists.mp hin
  exact ⟨s, u, hne, ⟨p, q, by simpa only [List.append_assoc] using he⟩,
    by rw [hlen, TernarySixPalindromes.rootLength_signed], hle⟩

theorem optimal_nonstrict_target : IsLeast {c : ℕ | WeakTarget c} 20 := by
  refine ⟨nonstrict_twenty_target, ?_⟩
  intro c hc
  change WeakTarget c at hc
  have h : Target (c + 1) 10 := by
    intro w hw hf hp
    obtain ⟨s, u, hne, hin, hlen, hle⟩ := hc w hw hf hp
    have hpos : 0 < u.length := List.length_pos_iff.mpr hne
    refine ⟨s, u, hne, hin, hlen, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact lt_of_le_of_lt hle (Nat.lt_add_of_pos_right hpos)
  have hmin := (optimal_integer_target (c + 1)).mp h
  omega

#print axioms nonstrict_twenty_target
#print axioms optimal_nonstrict_target

end ExternalTernarySixCheck

namespace ExternalDoubledGraphsCheck

open scoped BigOperators

/-- Independent adjacency description: remove the cyclic-neighbor pairs
and the extra chord from the complete graph. -/
def Adj (k : ℕ) (x y : Fin (2*k+1)) : Prop :=
  x ≠ y ∧
  (x.val + 1) % (2*k+1) ≠ y.val ∧
  (y.val + 1) % (2*k+1) ≠ x.val ∧
  (x.val, y.val) ≠ (0, 2) ∧ (x.val, y.val) ≠ (2, 0)

instance {k : ℕ} : DecidableRel (Adj k) := fun x y => by
  unfold Adj
  infer_instance

def GoodWeights {V : Type*} (adj : V → V → Prop) (w : V → V → ℕ) : Prop :=
  (∀ x y, w x y = w y x) ∧ (∀ x y, w x y ≤ 2) ∧
    (∀ x y, ¬ adj x y → w x y = 0)

def R {V : Type*} [Fintype V] (w : V → V → ℕ) (x : V) : ℕ :=
  ∑ y, w x y

def B {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → ℕ) (x : V) : ℕ :=
  ∑ y, if adj x y then 2 - w x y else 0

def Irregular {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (w : V → V → ℕ) : Prop :=
  ∀ x y, adj x y →
    (w x y = 0 ∨ R w x ≠ R w y) ∧
    (w x y = 2 ∨ B adj w x ≠ B adj w y)

private theorem mod_succ_iff {k : ℕ} (x y : Fin (2*k+1)) :
    (x.val + 1) % (2*k+1) = y.val ↔
      x.val + 1 = y.val ∨ (x.val = 2*k ∧ y.val = 0) := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases hl : x.val = 2*k
  · rw [show x.val + 1 = 2*k+1 by omega, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem canonical_adjacency {k : ℕ} (x y : Fin (2*k+1)) :
    (DoubledGraphs.familyGraph k).Adj x y ↔ Adj k x y := by
  rw [DoubledGraphs.familyGraph_adj]
  simp only [DoubledGraphs.cycleChordAdj, Adj, ne_eq, mod_succ_iff, Prod.mk.injEq]
  tauto

private theorem reference_blue_eq {k : ℕ} (C : DoubledGraphs.Coloring
    (DoubledGraphs.familyGraph k)) (x : Fin (2*k+1)) :
    B (Adj k) C.weight x = C.blue x := by
  unfold B DoubledGraphs.Coloring.blue
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : Adj k x y
  · rw [ite_eq_left h, ite_eq_left ((canonical_adjacency x y).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun ha => h ((canonical_adjacency x y).mp ha))]

/-- The exported proof yields symmetric legal raw weights on the canonical
labeled graph, with the final closing nonedge still usable. -/
theorem all_canonical_graphs (k : ℕ) (hk : 2 ≤ k) :
    ∃ w : Fin (2*k+1) → Fin (2*k+1) → ℕ,
      GoodWeights (Adj k) w ∧ Irregular (Adj k) w ∧
      B (Adj k) w ⟨2*k, by omega⟩ ≠ B (Adj k) w ⟨0, by omega⟩ := by
  obtain ⟨C, hC, hlast⟩ := DoubledGraphs.family_all_with_interface k hk
  refine ⟨C.weight, ⟨C.symm, C.le_two, ?_⟩, ?_, ?_⟩
  · intro x y h
    exact C.off x y fun hxy => h ((canonical_adjacency x y).mp hxy)
  · intro x y h
    have hlegal := hC ((canonical_adjacency x y).mpr h)
    have hbound := C.le_two x y
    constructor
    · by_cases hz : C.weight x y = 0
      · exact Or.inl hz
      · exact Or.inr (hlegal.1 (by omega))
    · by_cases ht : C.weight x y = 2
      · exact Or.inl ht
      · rw [reference_blue_eq, reference_blue_eq]
        exact Or.inr (hlegal.2 (by omega))
  · rw [reference_blue_eq, reference_blue_eq]
    exact hlast

private theorem irregular_iff_legal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : DoubledGraphs.Coloring G) :
    Irregular G.Adj C.weight ↔ C.Legal := by
  constructor
  · intro h x y hxy
    rcases h x y hxy with ⟨hr,hb⟩
    exact ⟨fun hp => hr.resolve_left (by omega), fun hp => hb.resolve_left (by omega)⟩
  · intro h x y hadj
    have hW := C.le_two x y
    constructor
    · by_cases he : C.weight x y = 0
      · exact Or.inl he
      · exact Or.inr ((h hadj).1 (by omega))
    · by_cases he : C.weight x y = 2
      · exact Or.inl he
      · exact Or.inr ((h hadj).2 (by omega))

/-- The D4 operation described on the complement, rather than by listing
the actual edges of the lifted graph. -/
def Replaced {V : Type*} (G : SimpleGraph V) (u v : V) :
    (V ⊕ Fin 4) → (V ⊕ Fin 4) → Prop
  | .inl x, .inl y => x ≠ y ∧ ¬ G.Adj x y ∧ (x,y) ≠ (u,v) ∧ (x,y) ≠ (v,u)
  | .inl x, .inr i | .inr i, .inl x => (x,i) = (u,0) ∨ (x,i) = (v,3)
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem replacement_is_complement {V : Type*} (G : SimpleGraph V) (u v : V)
    (x y : V ⊕ Fin 4) : (DoubledGraphs.liftGraph G u v)ᶜ.Adj x y ↔ Replaced G u v x y := by
  rw [DoubledGraphs.liftGraph_compl_adj]
  rcases x with x|i <;> rcases y with y|j
  · simp only [DoubledGraphs.pathReplacementAdj, Replaced, SimpleGraph.compl_adj,
      DoubledGraphs.link, ne_eq, Prod.mk.injEq]
    tauto
  · simp [DoubledGraphs.pathReplacementAdj, Replaced]
  · simp [DoubledGraphs.pathReplacementAdj, Replaced]
  · exact (show ∀ a b : Fin 4, DoubledGraphs.pathReplacementAdj G u v (.inr a) (.inr b) ↔
        a.val + 1 = b.val ∨ b.val + 1 = a.val by
      have h : ∀ a b : Fin 4, (DoubledGraphs.link 0 1 a b ∨
           DoubledGraphs.link 1 2 a b ∨ DoubledGraphs.link 2 3 a b) ↔
           a.val + 1 = b.val ∨ b.val + 1 = a.val := by decide
      exact h) i j

/-- The D4 conclusion checked using independently stated local comparisons
and a complement adjacency certificate. -/
theorem extension_of_raw_weights {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (w : V → V → ℕ) (hw : GoodWeights G.Adj w) (hl : Irregular G.Adj w)
    (hne : u ≠ v) (hn : ¬ G.Adj u v) (hc : 3 ≤ Fintype.card V)
    (hcap : ∀ x, G.degree x ≤ Fintype.card V - 3)
    (hp : (R w u, B G.Adj w u) ≠ (R w v, B G.Adj w v)) :
    ∃ (H : SimpleGraph (V ⊕ Fin 4)) (dH : DecidableRel H.Adj)
      (weight : (V ⊕ Fin 4) → (V ⊕ Fin 4) → ℕ),
      (∀ x y, Hᶜ.Adj x y ↔ Replaced G u v x y) ∧
      GoodWeights H.Adj weight ∧ @Irregular _ _ H.Adj dH weight ∧
      (∀ x y, G.Adj x y → weight (.inl x) (.inl y) = w x y) ∧
      (∀ x, R weight (.inl x) = R w x + 4 ∧
        @B _ _ H.Adj dH weight (.inl x) = B G.Adj w x + 4) ∧
      (∀ x, @SimpleGraph.degree _ H x (by letI := dH; infer_instance) ≤
        Fintype.card (V ⊕ Fin 4) - 3) ∧
      (∀ x y, (x,y) ∈ [(.inl u, .inr 0), (.inr 0, .inr 1), (.inr 1, .inr 2),
        (.inr 2, .inr 3), (.inr 3, .inl v)] →
        (R weight x, @B _ _ H.Adj dH weight x) ≠
        (R weight y, @B _ _ H.Adj dH weight y)) ∧
      Fintype.card (V ⊕ Fin 4) = Fintype.card V + 4 := by
  let C : DoubledGraphs.Coloring G := ⟨w, hw.1, hw.2.1, hw.2.2⟩
  have hC : C.Legal := (irregular_iff_legal C).mp hl
  obtain ⟨D, hD, hold, hinc, hbound, hpath, hcard⟩ :=
    DoubledGraphs.complement_path_lift C u v hne hn hc hcap hC hp
  refine ⟨DoubledGraphs.liftGraph G u v, inferInstance, D.weight, replacement_is_complement G u v,
    ⟨D.symm, D.le_two, D.off⟩, (irregular_iff_legal D).mpr hD, hold, hinc, hbound, ?_, hcard⟩
  intro x y hxy
  rcases hpath with ⟨ha,hb,hc,hd,he⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
  rcases hxy with h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> assumption

end ExternalDoubledGraphsCheck

#print axioms ExternalDoubledGraphsCheck.all_canonical_graphs
#print axioms ExternalDoubledGraphsCheck.replacement_is_complement
#print axioms ExternalDoubledGraphsCheck.extension_of_raw_weights

namespace ExternalDoubledPartitionCheck
open DoubledGraphs

variable {k : ℕ}

/-- Restate both degree restrictions on two explicit, complementary parts. -/

def partDegree (k : ℕ) (S : Finset (Fin (2*k+1))) (x : Fin (2*k+1)) :=
  (S.filter (fun y => (familyGraph k).Adj x y)).card

def SplitOK (k : ℕ) (A B : Finset (Fin (2*k+1))) : Prop :=
  (∀ x, x ∈ A ↔ x ∉ B) ∧
  (∀ x ∈ A, partDegree k A x < k) ∧
  (∀ x ∈ B, partDegree k B x + 2 ≤ k)

theorem forced_size (hk : 3 ≤ k) (A B : Finset (Fin (2*k+1))) (h : SplitOK k A B) :
    B.card = k ∧ A.card = k+1 := by
  rcases h with ⟨h,hA,hB⟩
  have he : A = Bᶜ := by ext x; exact (h x).trans Finset.mem_compl.symm
  subst A
  have hc : B.card = k := by
    apply family_defective_partition_card hk
    · intro x hx
      change partDegree k Bᶜ x ≤ k - 1
      have := hA x hx
      omega
    · intro x hx
      change partDegree k B x ≤ k - 2
      have := hB x hx
      omega
  refine ⟨hc, ?_⟩
  rw [Finset.card_compl, Fintype.card_fin]
  omega

theorem split_exists (hk : 3 ≤ k) :
    ∃ A B : Finset (Fin (2*k+1)), SplitOK k A B := by
  obtain ⟨B,hA,hB⟩ := family_defective_partition_exists hk
  refine ⟨Bᶜ,B,fun x => Finset.mem_compl,?_,?_⟩
  · intro x hx
    have h : partDegree k Bᶜ x ≤ k-1 := hA x hx
    omega
  · intro x hx
    have h : partDegree k B x ≤ k-2 := hB x hx
    omega

/-- Symmetric red-copy counts suffice. Local irregularity is not assumed. -/
theorem parity_impossible (hk : 3 ≤ k) (ho : Odd k)
    (A B : Finset (Fin (2*k+1))) (h : SplitOK k A B)
    (w : Fin (2*k+1) → Fin (2*k+1) → ℕ)
    (hs : ∀ x y, w x y = w y x) (hw : ∀ x y, w x y ≤ 2)
    (hz : ∀ x y, ¬ (familyGraph k).Adj x y → w x y = 0) :
    ¬ ((∀ x ∈ A, Even (∑ y, w x y)) ∧ (∀ x ∈ B, Odd (∑ y, w x y))) := by
  intro ⟨ha,hb⟩
  rcases h with ⟨h,hA,hB⟩
  have he : A = Bᶜ := by ext x; exact (h x).trans Finset.mem_compl.symm
  subst A
  let c : Coloring (familyGraph k) := ⟨w,hs,hw,hz⟩
  apply family_parity_partition_obstruction hk ho c B _ _ ha hb
  · intro x hx
    change partDegree k Bᶜ x ≤ k-1
    have := hA x hx
    omega
  · intro x hx
    change partDegree k B x ≤ k-2
    have := hB x hx
    omega

#print axioms forced_size
#print axioms split_exists
#print axioms parity_impossible
end ExternalDoubledPartitionCheck

namespace ExternalSymmetricUnitaryReductionCheck

open scoped BigOperators

variable {n : ℕ} [NeZero n]

private noncomputable def k (μ : ZMod n → ℂ) (d : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ l : ZMod n, μ l * ZMod.stdAddChar (l * d)

noncomputable def matrix (c : ZMod n) (μ : ZMod n → ℂ) (t : ZMod n) :
    Matrix (ZMod n) (ZMod n) ℂ :=
  fun a b => ZMod.stdAddChar (t*(a+b)) * ZMod.stdAddChar (c*(a^2+b^2)) * k μ (b-a)

noncomputable def equation (c c' : ZMod n) (μ ν : ZMod n → ℂ) : ℂ :=
  ∑ d : ZMod n, ZMod.stdAddChar ((c-c')*((((n+1)/2 : ℕ) : ZMod n))*d^2) *
    k μ d * star (k ν d)

theorem symmetry_and_unitarity (c t : ZMod n) (μ : ZMod n → ℂ)
    (hmod : ∀ l, ‖μ l‖ = 1) (heven : ∀ l, μ (-l) = μ l) :
    (matrix c μ t).transpose = matrix c μ t ∧
    matrix c μ t * (matrix c μ t).conjTranspose = 1 ∧
    (matrix c μ t).conjTranspose * matrix c μ t = 1 :=
  ⟨SymmetricUnitaryReduction.mat_transpose c t μ ⟨hmod,heven⟩,
    SymmetricUnitaryReduction.mat_mul_conjTranspose c t μ ⟨hmod,heven⟩,
    SymmetricUnitaryReduction.mat_conjTranspose_mul c t μ ⟨hmod,heven⟩⟩

theorem exact_trace (hn : Odd n) (c c' t u : ZMod n) (μ ν : ZMod n → ℂ) :
    Matrix.trace (matrix c μ t * (matrix c' ν u).conjTranspose) =
      equation c c' μ ν *
      ∑ s : ZMod n, ZMod.stdAddChar ((t-u)*s + (c-c')*((((n+1)/2 : ℕ) : ZMod n))*s^2) :=
  SymmetricUnitaryReduction.hs_factor _ (SymmetricUnitaryReduction.two_mul_q hn) c c' t u μ ν

abbrev Index (n : ℕ) := Fin ((n+1)/2) × ZMod n

noncomputable def matrices (c : Fin ((n+1)/2) → ZMod n)
    (μ : Fin ((n+1)/2) → ZMod n → ℂ) (p : Index n) : Matrix (ZMod n) (ZMod n) ℂ :=
  matrix (c p.1) (μ p.1) p.2

theorem scalar_conditions (hn : Odd n) (c : Fin ((n+1)/2) → ZMod n)
    (μ : Fin ((n+1)/2) → ZMod n → ℂ)
    (hmod : ∀ i l, ‖μ i l‖ = 1) (heven : ∀ i l, μ i (-l) = μ i l) :
    (∀ p r : Index n, p ≠ r → Matrix.trace
      (matrices c μ p * (matrices c μ r).conjTranspose) = 0) ↔
      ∀ i j, i < j → equation (c i) (c j) (μ i) (μ j) = 0 :=
  SymmetricUnitaryReduction.orthogonal_iff hn c μ (fun i => ⟨hmod i, heven i⟩)

def symmetricSpace (n : ℕ) : Submodule ℂ (Matrix (ZMod n) (ZMod n) ℂ) where
  carrier := { A | A.transpose = A }
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro A B hA hB
    change A.transpose = A at hA
    change B.transpose = B at hB
    change (A+B).transpose = A+B
    rw [Matrix.transpose_add, hA, hB]
  smul_mem' := by
    intro z A hA
    change A.transpose = A at hA
    change (z • A).transpose = z • A
    rw [Matrix.transpose_smul, hA]

private theorem space_eq (n : ℕ) : SymmetricUnitaryReduction.Sym n = symmetricSpace n := by
  ext A
  exact SymmetricUnitaryReduction.mem_sym_iff_transpose A

theorem exact_basis (hn : Odd n) (c : Fin ((n+1)/2) → ZMod n)
    (μ : Fin ((n+1)/2) → ZMod n → ℂ)
    (hmod : ∀ i l, ‖μ i l‖ = 1) (heven : ∀ i l, μ i (-l) = μ i l)
    (hE : ∀ i j, i < j → equation (c i) (c j) (μ i) (μ j) = 0) :
    (∀ p, (matrices c μ p).transpose = matrices c μ p) ∧
    (∀ p, matrices c μ p * (matrices c μ p).conjTranspose = 1) ∧
    (∀ p, (matrices c μ p).conjTranspose * matrices c μ p = 1) ∧
    (∀ p r, Matrix.trace (matrices c μ p * (matrices c μ r).conjTranspose) =
      if p = r then (n : ℂ) else 0) ∧
    LinearIndependent ℂ (matrices c μ) ∧
    Submodule.span ℂ (Set.range (matrices c μ)) = symmetricSpace n ∧
    (∃ B : Module.Basis (Index n) ℂ (symmetricSpace n),
      ∀ p, (B p : Matrix (ZMod n) (ZMod n) ℂ) = matrices c μ p) := by
  rw [← space_eq]
  exact SymmetricUnitaryReduction.reduction hn c μ (fun i => ⟨hmod i, heven i⟩) hE

theorem quantitative_trace (hn : Odd n) (c c' u : ZMod n) (μ ν : ZMod n → ℂ) :
    (∑ t : ZMod n, ‖Matrix.trace (matrix c μ t * (matrix c' ν u).conjTranspose)‖ ^ 2) =
      (n : ℝ)^2 * ‖equation c c' μ ν‖ ^ 2 :=
  SymmetricUnitaryReduction.hs_quantitative _ (SymmetricUnitaryReduction.two_mul_q hn) c c' u μ ν

private def chirp3 (i : Fin 2) : ZMod 3 := if i = 0 then 0 else 1

private noncomputable def spectrum3 (i : Fin 2) (l : ZMod 3) : ℂ :=
  let x : ℝ := if i = 0 then 2 * Real.sqrt 3 + Real.sqrt 15 else -2 * Real.sqrt 3 + Real.sqrt 15
  if l = 0 then 1 else (-3 + Complex.I * (x : ℂ)) / (3 + Complex.I * (x : ℂ))

theorem three_exact_family :
    (∀ p : Index 3,
      (matrices chirp3 spectrum3 p).transpose = matrices chirp3 spectrum3 p ∧
      matrices chirp3 spectrum3 p * (matrices chirp3 spectrum3 p).conjTranspose = 1 ∧
      (matrices chirp3 spectrum3 p).conjTranspose * matrices chirp3 spectrum3 p = 1) ∧
    (∀ p r : Index 3, Matrix.trace
      (matrices chirp3 spectrum3 p * (matrices chirp3 spectrum3 r).conjTranspose) =
      if p = r then (3 : ℂ) else 0) ∧
    (∃ B : Module.Basis (Index 3) ℂ (symmetricSpace 3),
      ∀ p, (B p : Matrix (ZMod 3) (ZMod 3) ℂ) = matrices chirp3 spectrum3 p) := by
  rw [← space_eq]
  exact ⟨SymmetricUnitaryReduction.three_symmetry_unitarity,
    SymmetricUnitaryReduction.three_gram,
    ⟨SymmetricUnitaryReduction.three_basis, SymmetricUnitaryReduction.three_basis_apply⟩⟩

theorem common_chirp_failure (hn : Odd n) (h3 : 3 ≤ n) (c : ZMod n)
    (μ : Fin ((n+1)/2) → ZMod n → ℂ)
    (hmod : ∀ i l, ‖μ i l‖ = 1) (heven : ∀ i l, μ i (-l) = μ i l) :
    ¬ (∀ p r : Index n, p ≠ r → Matrix.trace
      (matrices (fun _ => c) μ p * (matrices (fun _ => c) μ r).conjTranspose) = 0) :=
  SymmetricUnitaryReduction.common_chirp_obstruction hn h3 c μ (fun i => ⟨hmod i,heven i⟩)

#print axioms common_chirp_failure
#print axioms symmetry_and_unitarity
#print axioms exact_trace
#print axioms scalar_conditions
#print axioms exact_basis
#print axioms quantitative_trace
#print axioms three_exact_family

end ExternalSymmetricUnitaryReductionCheck
