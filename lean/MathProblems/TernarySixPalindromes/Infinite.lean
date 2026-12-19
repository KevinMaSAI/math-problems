import MathProblems.TernarySixPalindromes.Main

namespace TernarySixPalindromes

/-- The contiguous block of length `n` starting at position `i` in a one-sided word. -/
def streamWindow (a : Nat → Letter) (i n : Nat) : Word :=
  List.ofFn (fun j : Fin n => a (i + j.val))

@[simp] theorem streamWindow_length (a : Nat → Letter) (i n : Nat) :
    (streamWindow a i n).length = n := List.length_ofFn

/-- A finite word occurs at some position of the one-sided word. -/
def IsStreamFactor (w : Word) (a : Nat → Letter) : Prop :=
  ∃ i : Nat, streamWindow a i w.length = w

def StreamPalindromicFactors (a : Nat → Letter) : Set Word :=
  {w | IsStreamFactor w a ∧ IsPalindrome w}

def StreamAtMostSixPalindromes (a : Nat → Letter) : Prop :=
  (StreamPalindromicFactors a).Finite ∧ (StreamPalindromicFactors a).ncard ≤ 6

theorem streamWindow_of_factor {a : Nat → Letter} {i n : Nat} {p u q : Word}
    (h : streamWindow a i n = p ++ u ++ q) :
    streamWindow a (i + p.length) u.length = u := by
  have hn : n = p.length + u.length + q.length := by
    simpa only [streamWindow_length, List.length_append] using congrArg List.length h
  apply List.ext_getElem (streamWindow_length _ _ _)
  intro j hj hu
  have hn' : p.length + j < (streamWindow a i n).length := by
    simp only [streamWindow_length]
    omega
  have he := List.getElem_ofFn (f := fun k : Fin n => a (i + k.val)) (i := p.length + j) hn'
  have hx : (streamWindow a i n)[p.length+j]? = some (a (i + (p.length + j))) := by
    rw [List.getElem?_eq_getElem hn']
    exact congrArg some he
  rw [h, List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega)] at hx
  have hsub : p.length + j - p.length = j := by omega
  rw [hsub, List.getElem?_eq_getElem hu] at hx
  simpa only [Nat.add_assoc, streamWindow, List.getElem_ofFn] using (Option.some.inj hx).symm

theorem streamWindow_isStreamFactor (a : Nat → Letter) (i n : Nat) :
    IsStreamFactor (streamWindow a i n) a := by
  exact ⟨i, by rw [streamWindow_length]⟩

theorem streamWindow_atMostSixPalindromes {a : Nat → Letter}
    (hp : StreamAtMostSixPalindromes a) (i n : Nat) :
    AtMostSixPalindromes (streamWindow a i n) := by
  have hs : PalindromicFactors (streamWindow a i n) ⊆ StreamPalindromicFactors a := by
    intro u hu
    obtain ⟨p,q,h⟩ := factor_iff_exists.mp hu.1
    exact ⟨⟨i + p.length, streamWindow_of_factor h⟩, hu.2⟩
  exact ⟨hp.1.subset hs, (Set.ncard_le_ncard hs hp.1).trans hp.2⟩

/-- Every prescribed root-length scale occurs beyond every starting threshold. -/
theorem arbitrarily_late_fixed_scale (a : Nat → Letter)
    (hf : ∀ w, IsStreamFactor w a → NineFourthFree w)
    (hp : StreamAtMostSixPalindromes a) (s N : Nat) :
    ∃ (i : Nat) (u : Word), N ≤ i ∧ u ≠ [] ∧ u.length = rootLength s ∧
      streamWindow a i (2*u.length) = u ++ u := by
  let n := 64 * 2 ^ s
  obtain ⟨u, hu, hul⟩ := fixed_scale_64 s (streamWindow a N n)
    (by simp [n])
    (hf _ (streamWindow_isStreamFactor a N n)) (streamWindow_atMostSixPalindromes hp N n)
  obtain ⟨p,q,h⟩ := factor_iff_exists.mp hu.2
  refine ⟨N + p.length, u, Nat.le_add_right _ _, hu.1, hul, ?_⟩
  have he := streamWindow_of_factor h
  simpa only [List.length_append, Nat.two_mul] using he

/-- Square-root lengths are unbounded under the same two stream hypotheses. -/
theorem arbitrarily_long_stream_squares (a : Nat → Letter)
    (hf : ∀ w, IsStreamFactor w a → NineFourthFree w)
    (hp : StreamAtMostSixPalindromes a) (M : Nat) :
    ∃ (i : Nat) (u : Word), M < u.length ∧ streamWindow a i (2*u.length) = u ++ u := by
  obtain ⟨i,u,_,_,hul,h⟩ := arbitrarily_late_fixed_scale a hf hp M 0
  exact ⟨i,u,by
    rw [hul]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (rootLength_ge_pow M),h⟩

end TernarySixPalindromes
