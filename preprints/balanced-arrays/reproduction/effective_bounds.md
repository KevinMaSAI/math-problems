# Effective pieces for the next proof cycle

## A pointwise geometry bound
Let D_*(u) be the Euclidean torus distance to the nearest of the 16 points where all sines or all cosines vanish. If U=sum_i sin² u_i, the distance to the closest cosine-extreme point has square at most π²U/4, by |sin v|≥2|v|/π on |v|≤π/2. For the sine-extreme family use 3−U instead. Thus
    9−D²=4U(3−U)≥6 min(U,3−U) ≥ (24/π²) D_*².
For v=min(U,3−U)/3, AM-GM gives |C|+|S|≤(1−v)^(3/2)+v^(3/2), so
    1−|C|−|S|≥(1−1/√2) v ≥ c_* D_*²,
    c_* = (4/(3π²))(1−1/√2).
These inequalities hold globally, including nearest-point ties. In the large-r polynomial integral this gives a Gaussian bound outside and inside all 16 neighborhoods. For small r it also bounds the absolute integrand of the exponential endpoint approximation; no assumption about the signs of C or S is needed for that absolute bound.

## Effective comparison at the left endpoint without absolute-series cancellation
For w=R exp(iα), 0≤α≤π/4, and n≥16R, write
    u=4w(C−iS)/n + 2w²D/n².
Here |u|≤(35/8)R/n≤35/128<1. Use the power series for log(1+u) and
    |log(1+u)−u|≤|u|²/[2(1−|u|)].
It follows that |n log(1+u)−4w(C−iS)|≤20R²/n. Consequently if μ is normalized torus measure then
    |Q_n((w/n)^4)−L(w^4)|
    ≤ (20R²/n) exp(20R²/n) ∫ exp(4R(C cos α + S sin α)) dμ.
With c_* above, cos α−C cos α−S sin α≥(c_*/√2) D_*². The final integral is therefore bounded by
    exp(4R cos α) min(1, [16/(2π)^3](π/(2√2 c_* R))^(3/2)).
For the second bound split into cells for the 16 closest torus points and enlarge each centered coordinate box to R³ for the Gaussian integral. This retains the same exponential scale as L on the negative ray and gives compact error with explicit constants. It is useful for finite sign intervals once J is fixed.
 
## Phase points can be enclosed with rational arithmetic
With x=√2 r, p=(1+2x)+i(2x+3x²), B=x+i(x+2x²), and h=B/p. Then exp(2i Ψ_n(r)) has the same argument as p^(2n+3) conjugate(B)^3. All real and imaginary coefficients of this last polynomial in x are integers. The positive roots of its imaginary part at which the real part is positive are exactly the integer phase levels. Their index is unambiguous by the phase monotonicity proof. This gives a way to enclose phase points, then evaluate Q_n at nearby rational t=−x⁴/4 for a finite exact sign test instead of needing to use floating roots.

Still missing: sharp explicit constants for the two-saddle polynomial estimate, a numerical left anchor index with certified signs for all the inner intervals, and an explicit cutoff for the right endpoint. These inequalities alone do not close the all-n proof.
## Simplification: for very large negative t, keep the other two saddles

In the proof above, the reciprocal endpoint theorem is valid, but the final proof can avoid using it. For x=√2 r≥10, put
    p_± = (1±2x)+i(±2x+3x²),   B_± = ±x+i(±x+2x²),   h_±=B_±/p_±.
The 16 points split into four groups of four with values p_+, its conjugate, p_−, its conjugate. At both bad-sign groups, apply the same local logarithm and Gaussian calculation, now normalized by their own p_−, instead of dropping them. This is uniform for x≥10: both components of B_− have the same sign as the corresponding components of p_−, and Re h_− is a weighted average of x/(2x−1) and (2x²−x)/(3x²−2x), both ≥1/2. The moduli of p_± are comparable to x², and the logarithm remainder is O(|u|³) with one common fixed ball. The outside remainder is still O(exp(−c n)) relative to |p_+|^n, by the exact global quartic gap. The resulting normalized formula is
    Q_n(−r⁴)/A_n(r)
      = cos Ψ_n(r) + Δ_n(r) cos Ψ_n^−(r) + O(n^−1/2),
    Δ_n(r) = (|p_−|/|p_+|)^n (|h_+|/|h_−|)^(3/2).
The phase of the second cosine can be taken from the upper-half-plane p_− and the right-half-plane h_−. The bound on the remainder is uniform even as r→∞.

At a phase sample jπ with j≤floor(n/2)−1, π≤nπ/2−Ψ_n. Because arg B_+<π/2 and
    π/2−arg p_+ = arctan((1+2x)/(2x+3x²)) ≤ 2/(3x),
we get n/x≥(3π/2)n/(n+3/2)≥4π/3 for n≥12. Furthermore,
    |p_+|²−|p_−|²=8x+24x³,   |p_+|²<11x⁴   (x≥10).
It follows by −log(1−u)≥u that (|p_−|/|p_+|)^n ≤ exp(−12n/(11x)). The factor |h_+|/|h_−|≤|B_+|/|B_−|≤2: in the imaginary component, (2x²+x)/(2x²−x)<2, and the real components have equal magnitude. Hence Δ_n≤2^(3/2) exp(−16π/11)<1/10 at all these sample points. This is an explicit bound on the extra saddles.

For the main proof one may therefore retain every phase point j=J,...,m−1, using the small-to-middle r estimate for x<10 and the four-group estimate for x≥10. The endpoint t→−∞ has sign (−1)^m by the positive leading coefficient, so supplies the final sign bracket. Only the left endpoint needs a root-count match. In an effective version this avoids an entire separate reciprocal-endpoint certification. The distinct negative roots of the reciprocal limit remain a useful independent check. The improved large-x Gaussian remainder still needs an explicit numerical bound to obtain a usable cutoff.
