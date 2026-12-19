"""Fail closed if Lean reports an unapproved dependency or misses a target."""
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
expected = set(re.findall(r"^#print axioms (\S+)", (root / "Audit.lean").read_text(encoding="utf-8"), re.M))
required = {
    "explicit_symmetric_unitary_orthogonal_basis_five",
    "exists_symmetric_unitary_orthogonal_basis_five",
    "explicitBasisFive",
    "explicitBasisFive_apply",
    "CantorPalindrome.universal_cap_four",
    "CantorPalindrome.rational_witness_cap_four",
    "CantorPalindrome.sharp_obstruction",
    "CantorPalindrome.universal_cap_iff",
    "CantorPalindrome.sharp_palindrome_cap",
    "ParkingFunctions.maximizing_encoding_iff",
    "ParkingFunctions.alternatingA_maximizes",
    "ParkingFunctions.odd_unique_maximum",
    "ParkingFunctions.even_maximizers",
    "ParkingFunctions.maximum_value",
    "ParkingFunctions.tied_strictly_dominated",
    "ParkingFunctions.binary_class_dominated",
    "ParkingFunctions.Reference.size_eq_classSize",
    "CantorUniformTranslation.no_even_124",
    "CantorUniformTranslation.no_odd_147",
    "CantorUniformTranslation.explicit_uniform_cap_145",
    "CantorUniformTranslation.exists_uniform_rational_translation",
    "CantorUniformTranslation.explicit_uniform_cap_145_all",
    "CantorUniformTranslation.translation_reduced",
    "CantorUniformTranslation.no_even_124_all",
    "CantorUniformTranslation.no_odd_147_all",
    "CantorUniformTranslation.rationalWitness_attains",
    "CantorUniformTranslation.exists_rational_attainment",
    "CantorUniformTranslation.exists_irrational_attainment",
    "CantorUniformTranslation.fixed_shift_cap_iff",
    "CantorUniformTranslation.fixed_shift_irrational_cap_iff",
    "CantorUniformTranslation.no_algebraic_irrational_cantor_of_unbounded_palindromes",
    "TernarySixPalindromes.certificateFrontier_19_empty",
    "TernarySixPalindromes.structural_of_length",
    "TernarySixPalindromes.exists_encoded_factor",
    "TernarySixPalindromes.avoidsForbidden_of_iterate_factor",
    "TernarySixPalindromes.exists_tm_cut",
    "TernarySixPalindromes.rootLength_signed",
    "TernarySixPalindromes.fixed_scale_64",
    "TernarySixPalindromes.fixed_scale_48",
    "TernarySixPalindromes.proportional_square",
    "TernarySixPalindromes.proportional_square_explicit",
    "TernarySixPalindromes.every_fixed_scale",
    "TernarySixPalindromes.proportional_square_96",
    "TernarySixPalindromes.proportional_square_93_from_19",
    "TernarySixPalindromes.proportional_square_57",
    "TernarySixPalindromes.proportional_square_33",
    "TernarySixPalindromes.arbitrary_square_of_length_eight",
    "TernarySixPalindromes.w7_length",
    "TernarySixPalindromes.w7_free",
    "TernarySixPalindromes.w7_six",
    "TernarySixPalindromes.w7_square_free",
    "TernarySixPalindromes.arbitrary_guarantee_21_from_8",
    "TernarySixPalindromes.not_arbitrary_guarantee_of_le_seven",
    "TernarySixPalindromes.arbitrary_guarantee_21_iff",
    "TernarySixPalindromes.minimum_arbitrary_starting_length_21",
    "TernarySixPalindromes.w9_length",
    "TernarySixPalindromes.w20_length",
    "TernarySixPalindromes.w9_free",
    "TernarySixPalindromes.w20_free",
    "TernarySixPalindromes.w9_palindrome_catalogue",
    "TernarySixPalindromes.w20_palindrome_catalogue",
    "TernarySixPalindromes.w9_six",
    "TernarySixPalindromes.w20_six",
    "TernarySixPalindromes.w9_square_catalogue",
    "TernarySixPalindromes.w20_square_catalogue",
    "TernarySixPalindromes.w9_square_root_length",
    "TernarySixPalindromes.rootLength_ne_two",
    "TernarySixPalindromes.w20_prescribed_square_root_length",
    "TernarySixPalindromes.not_guarantee_of_le_nine",
    "TernarySixPalindromes.not_guarantee_of_le_twenty",
    "TernarySixPalindromes.square_root_three_or_five",
    "TernarySixPalindromes.odd_binary_square",
    "TernarySixPalindromes.even_binary_square",
    "TernarySixPalindromes.even_binary_square_or_exception",
    "TernarySixPalindromes.tmIter_encoded_length_odd_le",
    "TernarySixPalindromes.fixed_scale_even_refined",
    "TernarySixPalindromes.fixed_scale_odd_refined",
    "TernarySixPalindromes.proportional_square_21_large",
    "TernarySixPalindromes.proportional_square_21_from_10",
    "TernarySixPalindromes.boundary_length_le_one",
    "TernarySixPalindromes.tmIter_encoded_length_zero_exact",
    "TernarySixPalindromes.tmIter_encoded_length_single_even",
    "TernarySixPalindromes.tmIter_head_word",
    "TernarySixPalindromes.tmIter_boundary_single_even",
    "TernarySixPalindromes.tmIter_encoded_length_even",
    "TernarySixPalindromes.encode_length_append_le",
    "TernarySixPalindromes.even_descent_upper_if_short",
    "TernarySixPalindromes.optimal_even_descent_length_of_scaled",
    "TernarySixPalindromes.optimal_even_descent_length",
    "TernarySixPalindromes.optimal_even_two_descent_length",
    "TernarySixPalindromes.optimal_even_exception_two",
    "TernarySixPalindromes.tmIter_boundary_square_single",
    "TernarySixPalindromes.tmIter_lift_single_square",
    "TernarySixPalindromes.prescribed_square_nonstrict_20_large",
    "TernarySixPalindromes.prescribed_square_nonstrict_20_from_10",
    "TernarySixPalindromes.no_real_guarantee_of_le_twenty",
    "TernarySixPalindromes.guarantee_real_iff",
    "TernarySixPalindromes.real_coefficient_infimum_set",
    "TernarySixPalindromes.square_of_length_ten",
    "TernarySixPalindromes.exists_prescribed_square_from_10",
    "TernarySixPalindromes.proportional_square_29_from_10",
    "TernarySixPalindromes.OptimalThresholdSearch.frontier_eight_list",
    "TernarySixPalindromes.OptimalThresholdSearch.frontier_ten_empty",
    "TernarySixPalindromes.proportional_square_33_from_10",
    "TernarySixPalindromes.proportional_square_29_from_33",
    "TernarySixPalindromes.OptimalThresholdSearch.mem_frontier",
    "TernarySixPalindromes.encode_iter_repeat_prefix",
    "TernarySixPalindromes.encode_extra_iter_has_large_period",
    "TernarySixPalindromes.avoidsExtra_of_iterate_factor",
    "TernarySixPalindromes.period_two_blocks_and_prefix",
    "TernarySixPalindromes.avoidsExtraPeriod_of_iterate_factor",
    "TernarySixPalindromes.threshold_33_iff",
    "TernarySixPalindromes.minimum_starting_length_33",
    "TernarySixPalindromes.guarantee_iff_of_constant_ge_21",
    "TernarySixPalindromes.guarantee_iff_of_threshold_le_20",
    "TernarySixPalindromes.optimal_integer_constant",
    "TernarySixPalindromes.minimum_integer_constant",
    "TernarySixPalindromes.optimal_starting_length",
    "TernarySixPalindromes.minimum_starting_length",
    "TernarySixPalindromes.optimal_parameters",
    "TernarySixPalindromes.fixed_scale_18_shifted",
    "TernarySixPalindromes.fixed_scale_30_shifted",
    "TernarySixPalindromes.arbitrarily_late_fixed_scale",
    "TernarySixPalindromes.arbitrarily_long_stream_squares",
}
if not required <= expected:
    raise SystemExit(f"Missing mandatory audit targets: {sorted(required - expected)}")

for path in [root / "MathProblems.lean", root / "Audit.lean", root / "Specification.lean", *sorted((root / "MathProblems").rglob("*.lean"))]:
    text = path.read_text(encoding="utf-8")
    match = re.search(r"\b(?:sorry|admit|sorryAx|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool|trustCompiler)\b|^\s*axiom\b", text, re.M)
    if match:
        raise SystemExit(f"{path.relative_to(root)}: forbidden source token {match.group(0)!r}")

completed = subprocess.run(
    ["lake", "env", "lean", "Audit.lean"], cwd=root,
    encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
)
print(completed.stdout, end="")
if completed.returncode:
    raise SystemExit(completed.returncode)

allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
pattern = r"^'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
for match in re.finditer(pattern, completed.stdout, re.M):
    name, axiom_list = match.groups()
    short = name.removeprefix("SymmetricUnitaryFive.")
    seen.add(short)
    dependencies = {item.strip() for item in (axiom_list or "").split(",") if item.strip()}
    if dependencies - allowed:
        raise SystemExit(f"{name}: unexpected axioms {sorted(dependencies - allowed)}")
if not expected or expected - seen:
    raise SystemExit(f"Missing audit output for {sorted(expected - seen)}")
print(f"Passed the axiom allowlist for {len(expected)} declarations.")
