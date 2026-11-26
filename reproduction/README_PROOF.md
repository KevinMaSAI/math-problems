# Proof and exact replay: fixed four-column balanced binary arrays

**Theorem.** Let Q_n enumerate labeled n×4 binary matrices with every row of sum at most 2, and every column of common sum k, with weight t^k. For all n≥0, Q_n has degree floor(n/2) and has that many distinct strictly negative roots. The constants for n=0 and n=1 are 1. This is the fixed-four problem, not the all-dimension conjecture or the additional consecutive-interlacing conjecture.

This is a computer-assisted proof, not a numerical root calculation, a Lean verification, or peer review. The arithmetic program verifies signs at rational points, not near computed roots. The uniform analytic estimates handle all infinitely many n≥6000. No public submission is included or authorized.

## Reading map

1. Original definitions, literature, and exact count: original_request.txt and sections up to and including “Integral and saddle points” of research_report.md. The latter includes a historical asymptotic route; its old “all-n question not settled” heading describes that checkpoint, not this assembly. The other old checkpoint records are preserved for reproducibility.
2. Exact monotonicity of the phase, and a separate structural result: structure_and_phase.md. Geometric lemmas and four-group far-tail treatment: effective_bounds.md.
3. Uniform estimates: explicit_bulk_bounds.md (analytic geometry and the j>=31 statement for n>=3000) and compact_39_proof.md (j>=39 for n>=384). All constants are rigorous checks or rational-enclosure calculations. At a phase sample, the sign is (−1)^j.
4. n≥6000: explicit_n6000_proof.md. Its title describes its range. The first 30 signs use the limiting function plus a quantitative uniform comparison; its early comparison preserves points in the required order before phase sample 31. No assertion about zeros of the limiting entire function is needed for this proof; only its 30 signs and margins.
5. Finite bridge: finite_matchings_method.md and finite_first38.py. The program does not compute every coefficient for each large n; it computes first 151 coefficients, verifies early signs with a rigorous absolute tail enclosure, and checks that the last rational sample precedes the analytic phase sample 39. This suffices because all remaining signs are already uniform analytically. Uses exact positive integer coefficient arithmetic and a rational arctangent upper bound in the transition. For the replay, run this bridge through 2999. Separately, finite_first30.py verifies 3000..5999 using 30 samples and the analytic bounds from j=31.
6. Small n: finite_phase_fast.py tests every sign up to n=384, so even the low rows not covered by the analytic bulk are included. audit_middle_coefficients.py checks the early coefficient algorithm by an independent direct formula.

## Replay

Python 3, standard library only; do not use -O (checks use assert). From the extracted directory run:
    python -B replay_all.py

It invokes these files:
    python -B audit_bulk_constants.py
    python -B audit_compact_39.py
    python -B left_effective_margins.py
    python -B left_transfer_cert.py 6000 --shifted
    python -B audit_middle_coefficients.py
    python -B finite_phase_fast.py 384
    python -B finite_first38.py 385 2999
    python -B finite_first30.py 3000 5999

Each script checks exactly what is claimed; the final theorem also uses the analytic inequalities in the Markdown proof files. The finite programs print checkpoints and should exit 0. Typical timings for the longer checks are in their captured logs. Nonfinite theory is proved in the written argument, not asserted by the test script. Floating point in the two finite scripts only proposes dyadic sample locations; any inputs used to establish signs and ordering are checked by integer or rational arithmetic.

## Root-count splice

The degree is m=floor(n/2) by the row cap and the legal array consisting of k rows of type 1100, k of type 0011 and zeros. The constant term is 1. For the finite bridge, take the first 38 certified rational points, the exact integer phase nodes from j=39 to m−1, and one sufficiently far negative point of sign (−1)^m. For 3000..5999 use 30 certified rational points from the separate finite replay, followed by phase nodes from j=31. For the infinite range use the uniform analytic left endpoint with the same phase starting level 31. The small-n test has rational points for every interior sign. In each case these are increasing radii; the intervals are disjoint, and 0 supplies the initial positive sign. The intermediate value theorem gives m distinct negative roots, exhausting the degree. This also proves simplicity, without assuming it when deciding signs.

## Limits
This proves precisely this polynomial family. It does not assert priority, external independent verification, publication, or an analogous result for more columns. The public work checked earlier is linked in research_report.md. No contact, posting, or payment was made.


