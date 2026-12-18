# Real zeros of balanced binary array polynomials with four columns

**Result.** For labeled binary arrays with four columns, row sums at most two, and all column sums equal to k, the enumerator by k has exactly floor(n/2) distinct negative real zeros. This repository covers all n for the fixed-four problem. It does not claim consecutive interlacing or the conjecture for other column counts.

- [English preprint (PDF)](balanced_arrays_u24_paper.pdf) and [LaTeX source](balanced_arrays_u24_paper.tex).
- [Complete downloadable archive](https://github.com/KevinMaSAI/math-problems/blob/main/preprints/balanced-arrays/balanced_arrays_u24_research_complete.zip).
- [Expanded proof and exact replay](reproduction/README_PROOF.md), [reverse audit](reproduction/reverse_audit.md), and [AI disclosure](AI_DISCLOSURE.md).

The mathematical estimates cover every n >= 6000. Exact integer and rational signs cover 0 <= n <= 5999. The proof counts roots using disjoint intervals of sign change; floating-point values only propose some rational sampling locations. The manuscript is an unreviewed preprint.

## Replay

From this checkout or the extracted ZIP use Python 3 (standard library only):

    cd reproduction
    python -B replay_all.py

Do not use Python optimization flags that disable assertions. See the mathematical estimates in the paper and the expanded proof notes: the replay checks the arithmetic certificates, not the analytic arguments. See CLEAN_ZIP_REPLAY.txt for a clean-extraction run and SHA256SUMS.txt (in the ZIP) for file-integrity checks. Build the manuscript with an AMS-LaTeX distribution or Tectonic.

