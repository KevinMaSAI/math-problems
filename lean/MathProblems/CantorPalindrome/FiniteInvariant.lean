import MathProblems.CantorPalindrome.Certificates.Verified

namespace CantorPalindrome

/-- A valid finite carry history exists for every finite shift word. -/
theorem reachable_nonempty_four (us : List Digit) : ∃ p, p ∈ reachable 4 us :=
  run_nonempty_of_certificate Certificate.allRows us initial
    ⟨Certificate.start, Certificate.start_lt, inclusionCheck_sound Certificate.start_included⟩

end CantorPalindrome
