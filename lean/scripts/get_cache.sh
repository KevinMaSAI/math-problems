#!/usr/bin/env bash
# Fetch only dependencies of the checked Lean library.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t imports < <(grep -h '^import Mathlib\.' MathProblems/SymmetricUnitaryFive/*.lean | awk '{print $2}' | sort -u)
test "${#imports[@]}" -gt 0
lake exe cache get "${imports[@]}"
