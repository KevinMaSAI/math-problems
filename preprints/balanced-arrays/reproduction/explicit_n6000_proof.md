# Effective theorem for n ≥ 6000; the finite middle range is not closed

All matrices and polynomials are exactly as in original_request.txt. The numerical part of the proof uses only rational/integers; there are no floating root computations in the verification below.

## 1. Interior phase samples
Use explicit_bulk_bounds.md, in particular its final small-x improvement. At all interior phase nodes Ψ=jπ with 31≤j≤floor(n/2)−1 and n≥3000 it gives sign (−1)^j. The bounds are uniform all the way to the last such node. Run python -B audit_bulk_constants.py to replay the numerical constants.

## 2. First thirty signs
Let R_j=(111j+42)/100, 1≤j≤30, L(z)=sum z^k/(k!)⁴, q=2√2 R, w=R exp(iπ/4), and w'=R' exp(iπ/4), where
    R' = R + R²/(√2 n).
We prove that Q_n(−(R'/n)^4) has sign (−1)^j for n≥6000 when R=R_j. Compared with the unshifted approximation, this adjustment matches the principal phase of the two good saddle groups to first order; no root itself is approximated.

Write Z=C−iS. The torus integrands of L(w⁴) and Q_n((w'/n)^4) are exp(4wZ) and [1+4(w'/n) Z +2(w'/n)²D]^n. Define K=2D−8Z². In the original four column variables, K=−(1/2) sum exp(2i σ_l⋅u), since e_2−(1/2)e_1²=−(1/2)sum x_l². Thus |K|≤2. Equivalently K=−2 product cos(2u_i)+2i product sin(2u_i). The cubic term of log(1+e_1+e_2) is −e_1³/6+(e_1/2)sum x_l², whose modulus is at most (56/3)(R'/n)^3.

For R'/n ≤1/16, the remaining fourth and higher terms, after multiplication by n, are bounded by 250 R'^4/n³. To see it, write u_1=e_1, u_2=e_2, |u_1|≤4R'/n and |u_2|≤6(R'/n)^2. From log(1+u_1+u_2) through degree three in (u_1+u_2), all terms beyond cubic order in R'/n contribute at most [18+96+144/16+72/16²] R'^4/n³ after multiplication by n. The log tail contributes at most [(35/8)^4/(4(1−35/128))] R'^4/n³. The sum is <250. For n≥3000 and each chosen R≤33.72, R'<34 and the cubic plus higher errors total ≤22 R'^3/n².

Subtract the positive real log-normalization 2R²/n, and let Δ(u) be the resulting difference of exponents between Q_n and L. Set U=R²/n and B=27 R³/n². Using 4(w'−w)=(2+2i)R²/n, replacing R'^2 by R² in the quadratic term (error at most (2√2+R/n)R³/n²) and bounding 22 R'^3/n² gives
    Δ(u) = U[(2+2i)Z+iK−2] + E(u),   |E(u)|≤B.
The bracket has modulus <7 globally, by |Z|≤1 and |K|≤2. Its real part is 2(C+S)−16CS−2≤2. Thus everywhere
    |exp(Δ)−1| ≤ (7U+B) exp(2U+B).
For v≤1/2 near a good point the bracket vanishes at the center. The variation of Z is ≤(1/2+1/(6√3))v²< (3/5)v², and that of K is at most [4+8/(3√3)]v² by the cos/sin product for K. Thus its modulus is ≤8v². Its real part on those balls is ≤ −2(37/100)v²+16 v³/(3√3)≤v². This uses the near-point gap bound 1−C−S≥(37/100)v² (from the cosine upper bound and the sine product already used in explicit_bulk_bounds.md). Hence the sharper inner integrand bound is
    |exp(Δ)−1| ≤ (8U v²+B) exp(U/4+B).
Both estimates follow from the integral form for exp z−1, which only requires an upper bound on Re z, not |z|, in the exponential factor.

## 3. Rational bounds for the integrated error and the limiting sign
Divide the integrated error by exp(q)R^(-3/2); this is a positive quantity. Put f(y)=(2/√π)(y+1/(2y))exp(−y²). The eight good balls of radius 1/2 contribute at most
    G (8U·3/(2·(37/100)q)+B) exp(U/4+B),
    G = 1/[π·(2√2)(37/100)]^(3/2).
This follows by bounding exp(q(C+S−1)) there by exp(−(37/100)qv²), integrating over all space and using its second radial moment. The eight bad balls have C+S≤0; their combined normalized volume is R^(3/2)/(6π²) times exp(−q). On the annuli [1/2,3/4] and [3/4,1] the same geometric estimates give 1−|C|−|S|≥v²/4 and ≥v²/6, respectively. Use Gaussian tails from the 16 cells. For d≥1 use the bound 1−|C|−|S|≥1/5. Thus the outside part contributes at most
    (7U+B) exp(2U+B) · [
        R^(3/2)exp(−q)/(6π²)
        + 2 f(√(q/16))/[π·(2√2)/4]^(3/2)
        + 2 f(√(3q/32))/[π·(2√2)/6]^(3/2)
        + R^(3/2)exp(−q/5)
    ].
The simpler global bound R^(3/2)(7U+B) exp(2U+B) is also valid and useful at small R. Both decrease for fixed R as n increases.

Replay python -B left_transfer_cert.py 6000 --shifted. Each of the thirty limiting signed values (−1)^jL(−R_j⁴) is bounded below by two consecutive alternating partial sums through degree 160 and 161. For the upper error use the preceding formulas and rational sqrt and exp enclosures. The program uses q truncated down inside f and exp(−q) (they are decreasing), π bounded from both directions as needed, and upper bounds exp((283/100)R) for the limiting exponential factor. It verifies that the error for each j is strictly below its signed limiting value. The largest ratio bound is at most 989/1000, at j=7. The same file can verify the unshifted threshold 10000 as a cross-check, with shifted=False and |Δ|≤2R²/n+22R³/n². The shifted proof at n=5000 or 3000 using these particular bounds does not certify the endpoint signs; that is a failed bound, not a sign counterexample.

## 4. Root count and precise gap
The first thirty radii R'_j/n are increasing. They precede the phase node j=31: Ψ(R'_{30}/n)≤2√2 R'_{30}≤2√2 R_{30}+2R_{30}²/n<31π, using n≥6000, R_30=33.72, √2<10/7 and π>3.14. This upper estimate follows because arg h_+≥0 and arg p_+≤2x. The exact phase monotonicity was established earlier and is independent of any claim about the roots. Starting with sign +1 at t=0, use the first thirty signs, then the integer phase signs j=31,...,floor(n/2)−1, then sign (−1)^floor(n/2) at a sufficiently far negative point (positive leading coefficient). These give floor(n/2) disjoint sign brackets of the degree floor(n/2) polynomial, which proves all its roots are simple and negative for n≥6000.

Exact finite tests from the first cycle establish this for all 0≤n≤256. This project does not yet resolve 257≤n≤5999, so no all-n claim. The n≥6000 argument is not peer-reviewed or formalized. The explicit bounds have an independent arithmetic replay; the analytic inequalities and the root-count splice have been reverse-checked in a separate pass, including the .4/.5/.75/1 regions, conjugacy, ordering, powers in the Gaussian tails, and use of a positive real normalization.

