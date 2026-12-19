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
