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
