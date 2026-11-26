# Explicit bulk sign bounds (second cycle, 2026-11-26)

This proves an effective bulk sign theorem, not an all-n result. Coordinates C, S, D and the uniform torus integral are in research_report.md. Set x=√2 r, w=r exp(iπ/4), and p_±=1±4w+6w², h_±=(±2w+4w²)/p_±. Write Ψ=n arg p_+−(3/2)arg h_+. Good balls are the eight points with value p_+ or its conjugate; bad balls the eight with p_− or its conjugate. Use radius δ=1/4 (these balls are disjoint). Normalize by A=8 |p_+|^n π^(3/2)/((2π)^3(n|h_+|)^(3/2)).

## Explicit local lemma for p_+ at all x>0, and p_− at x≥10

Let p,h be the value and quadratic coefficient at the chosen point (using conjugates if appropriate), s=Re h, and H=(2r+4r²)/|p|. Then 0<s≤1, |h|/s≤√2 and H≤3s.

For the plus point, arg h is between 0 and π/4 by the exact phase monotonicity calculation in structure_and_phase.md (there arg h itself decreases). The real/imag component ratios of B=2w+4w² to p are ≤2/3, so |h|≤2/3. If r≥1/√6, arg p≥π/4; the real projections onto the direction of p of w and w² are both ≥1/√2 their absolute values. If r≤1/√6, the w projection alone is ≥1/√2 times its absolute value, and the w² projection is nonnegative, giving H/s≤√2(1+2r)<3. Also s≥min(x,1)/3 by the two component ratios x/(1+2x) and (x+2x²)/(2x+3x²), since Re(B/p) is a weighted average of them.
For the minus point with x≥10, the two ratios are x/(2x−1) and (2x²−x)/(3x²−2x), both between 1/2 and 3/4; |h|≤3/4 and s≥1/2. Both B and p are in the second quadrant and within π/4 of its positive imaginary boundary, hence |h|/s≤√2. Also H=(√2 x+2x²)/|p| ≤ (√2 x+2x²)/(3x²−2x)<1≤ 2s.

In local coordinates u and with v=|u|≤δ,
    G(u)/p = 1+E(u)+O(u),
where E is the even part excluding the constant, and O is odd. The exponent step vectors of the singleton and pair terms have lengths √3 and 2, respectively. Within each type the sum of squared projections is, respectively, 4v² and 8v² (including all signs). Taylor's scalar cosine bound |cos y−1+y²/2|≤y⁴/24 therefore gives
    |E(u)+h v²| ≤ (H/3)v⁴ ≤ s v⁴.
The exact odd part is a constant of modulus 4r/|p| times sin u_1 sin u_2 sin u_3. Thus |O(u)|≤(2H/(3√3))v³≤(6/5)s v³. These apply at a minus point as well because its singletons all change sign while its pairs do not. On the ball, |E±O|≤(9/5)s v²≤9/80. By the log series bound |log(1+z)−z|≤|z|²/[2(1−|z|)],
    log(G(u)/p) = −h v² + O(u)+J(u),     |J(u)|≤3s v⁴.
Here the symbol O(u) is the individual odd function, not asymptotic big-O. Pairing points u and −u cancels the odd first-order contribution; the resulting pointwise absolute difference from exp(−nh v²) is at most
    exp(−ns v²/2) [3 ns v⁴ + (18/25)(ns)² v⁶],
since (6/5)δ+3δ²<1/2, |e^z−1|≤|z|e^|z|, and |cosh z−1|≤(|z|²/2)e^|z|. Integrating over R³, and dividing by the modulus π^(3/2)(n|h|)^−3/2 of the main Gaussian, bounds the paired error by 600/(ns). Indeed the v⁴ and v⁶ moments of exp(−a v²) are π^(3/2)(15/4)a^−7/2 and π^(3/2)(105/8)a^−9/2, and |h|/s≤√2. The relative Gaussian tail off the actual ball is <5 exp(−ns/32) (retain half its real quadratic exponent and bound the other half by its value at v=δ). This proves the local relative-error bound
    E_loc(s) = 600/(ns) + 5 exp(−ns/32).     (A)

## Region x≥10, n≥3000, at interior integer phase samples

The exact squared-modulus expansion is
    |G|²=1+4x(C+S)+8x²(C²+S²)+4x³D(C−S)+x⁴D².
Each term separately reaches its upper bound at a good point. With d the distance to the nearest of the 16 points, 9−D²≥24d²/π². Plus |p_+|²<11x⁴ in this regime, so the modulus normalized by |p_+| to power n is at most exp(−n d²/10). Off all balls, split this exponent into two equal parts, bound one by exp(−n/320), and bound the other by integrating Gaussians on the 16 nearest-point cells. After normalization by A the outside error is bounded by
    2(20 |h_+|)^(3/2) exp(−n/320) < 100 exp(−n/320),
using |h_+|≤2/3. The local error contribution of the good points is (A) with s≥9/20; that of the eight bad points is (A) with s≥1/2 times Δ=(|p_-|/|p_+|)^n(|h_+|/|h_-|)^(3/2). At phase jπ for j≤floor(n/2)−1 one has Δ<1/10 by the explicit estimate in effective_bounds.md. In particular the bad main term has absolute value ≤Δ. At n≥3000 the total error from the good main cosine is no more than
    (11/10)[600/1350+5 exp(−1350/32)] + 100 exp(−3000/320)+1/10 < 3/5.
Hence sign (−1)^j at all such samples. This is a numerical cutoff for the right region, not for every sample.

## Region 0<x≤10 and λ=n min(x,1)≥60000

Here a simultaneous global bound is |G/p_+|^n ≤ exp(−λ d²/100).
For x≤1/2, use |p_+|²<8, 1−C−S≥1−|C|−|S|≥ d²/15, and the first loss 4x(1−C−S) in the squared modulus. The stated geometry inequality follows from AM-GM and the concavity in v of 1−v^(3/2)−(1−v)^(3/2), on 0≤v≤1/2: its chord slope is 2−√2, and min(sum sin²,sum cos²)≥4d²/π². For x≥1/2 use |p_+|²≤113x⁴ (expand p_+ explicitly) and 9−D²≥24d²/π²; both estimates imply the claimed exponent, by √(1−z)≤exp(−z/2). The exterior contribution after normalization by A is <16000 exp(−λ/3200), retaining half the pointwise decay and using |h_+|≤2 min(x,1).

In each bad ball, 1−C−S≥1 and D(C−S)≤−2. For example C=−∏cos u_i, |S|≤(δ/√3)³, D≥3−2δ² in a C=−1 ball, and ∏cos u_i≥1−δ²/2; the S=−1 ball is analogous with swapped roles. For x≤1/2 the first loss and |p_+|²<8 give a bound exp(−nx/4). For 1/2≤x≤10 use the cubic loss ≥20x³ and |p_+|²≤113x⁴, giving exp(−n/113). Both imply exp(−λ/113). Combine geometrically with the preceding global bound (take square roots of both bounds and multiply), integrate on the eight bad balls, and normalize by A. This contribution is at most 8000 exp(−λ/226).
Each good local term has ns≥λ/3, so after summing good terms the total cosine error is bounded by
    1800/λ + 5 exp(−λ/96) + 16000 exp(−λ/3200) + 8000 exp(−λ/226)
    < 1/25 at λ≥60000.
The sign at integer phase jπ is (−1)^j.

## Consequences and scope

Combining both regions, all phase samples with 40000≤j≤floor(n/2)−1 have sign (−1)^j. In fact for x≤1, arg p_+≤(2x+3x²)/(1+2x)≤2x and arg h_+≥0, so n x≥jπ/2>60000 for those samples; for x≥1, n≥2j. The more precise region bounds are given above. Together with the leading-coefficient sign at −∞, for n≥80002 this rigorously supplies at least floor(n/2)−40000 distinct negative real roots. It neither counts the missing roots near zero nor promises a practical threshold.

The constants for the compact region are deliberately loose. Retaining the odd-term cancellation gives order 1/(ns) instead of order 1/sqrt(ns), but the coarse outside-all-balls bound now dominates the constants. The next pragmatic step is to tighten it near the eight actual good points, then match exact left-limit signs (as opposed to brute force in n). No public release.
## Sharper compact-region exterior: λ≥2500 suffices

This replaces the coarse compact bound above (not the x≥10 argument). For d≤1/2, center at the nearest of the 16 special points and let v=d. In the cosine-centered case, |C|≤exp(−v²/2) (cos y≤exp(−y²/2) in this box) and |S|≤(v/√3)^3. Thus
    1−|C|−|S| ≥ v²/2−v⁴/8−v³/(3√3) ≥ v²/3.
Swap C,S at a sine-centered point. Also U=sum sin² u_i in the cosine-centered box has (11/12)v²≤U≤v²; thus 9−D²=4U(3−U)≥10v². Swap U and 3−U in the other case. The scalar inequalities used here follow from the Taylor bounds for cos(2y) and e^(−z); the rational margin for the first displayed lower bound can also use √3>5/3. Now write M=|p_+|²=1+4x+8x²+12x³+9x⁴. The losses yield
    |G/p_+|^n ≤ exp(−λ d²/8)  (d≤1/2, λ=n min(x,1)).
For x≤1, this follows from (4/3+10x³)/M≥1/4: subtract M/4 to get ≥13/12−x−2x²+(19/4)x³, positive by splitting at x=1/2. For x≥1 use M≤34x⁴, so 10x⁴/(2M)>1/8.

For d≥1/2, the nearest cosine-centered point and the nearest sine-centered point each have distance ≥1/2. In the corresponding axis-wise nearest boxes all centered coordinate magnitudes are ≤π/2. Scale down each coordinate vector with norm ≥1/2 to norm exactly 1/2, so by monotonicity each sin² only decreases. The preceding bound on sin² of the scaled coordinates then gives min(U,3−U)≥11/48. Therefore
    1−|C|−|S|≥ (2−√2) min(U,3−U)/3 ≥ 11/288,
    9−D²≥6 min(U,3−U)≥11/8.
It follows that |G/p_+|^n ≤ exp(−λ/70) on this outer region. For x≤1 the necessary algebraic inequality is 11/72+(11/8)x³≥M/35, obtained by replacing the −(9/35)x⁴ term of the difference by −(9/35)x³ and splitting at x=2/5. For x≥1 use M≤34x⁴.

The annular tail 1/4≤d≤1/2 contributes relative to A at most 2·32^(3/2) exp(−λ/256), by retaining half the pointwise Gaussian decay. The entire d≥1/2 region contributes at most π^(3/2)(2λ)^(3/2)exp(−λ/70), by the total normalized torus volume and n|h_+|≤2λ. Near each bad ball retain the average of the separate exponents −λ/113 and −λ d²/8 already shown. Integrating only the eight cells gives ≤32^(3/2)exp(−λ/226). The good balls still have (A). Overall the error from the good main cosine is bounded by
    1800/λ + 5exp(−λ/96) + 2·32^(3/2)exp(−λ/256)
      + π^(3/2)(2λ)^(3/2)exp(−λ/70) + 32^(3/2)exp(−λ/226).
At λ≥2500 this is <4/5; each summand decreases on this range. The rights on the other region x≥10 with n≥3000 remain <3/5. Consequently **j≥1600**, rather than j≥40000, suffices for every interior phase sample j≤floor(n/2)−1: x≤1 gives nx≥jπ/2>2500, and x≥1 gives n≥2j. At n≥3202 we now account for at least floor(n/2)−1600 distinct negative roots with explicit estimates. This does not resolve the first 1600 left-end sign brackets.

Arithmetic audit note: the bound 1−exp(−v²/2)−v³/(3√3)≥v²/3 at v≤1/2 follows from 1/2−1/32−1/(6√3)>1/3. The pair bound near d=1/2 has coefficient 4·(11/12)·(11/4)=121/12>10. The scalar inequalities remain valid at nearest-point ties.
## Stronger compact region using the real curvature, ns≥120 (supersedes λ≥2500)

Write s=Re h_+, T=ns, M=|p_+|² and Ms=x+4x²+7x³+6x⁴. The following uses all four losses in the exact squared modulus, rather than only the first and last. In a cell with nearest-point distance v, set U_* = min(sum sin² angles, sum cos² angles). For v≤1/2, in the nearest point's centered coordinates the corresponding one of those sums satisfies (11/12)v²≤sum≤v²≤1/4, hence is indeed U_*. In both families we have
    1−|C|−|S| ≥ v²/3,
    1−C²−S² ≥ (5/6)v²,
    3−|D(C−S)| ≥ (11/6+1−11/72)v²,
    9−D² ≥ 10v².
The second bound follows from exp(−v²)+v⁶/27 for C²+S². The third uses |D|≤3−(11/6)v² and |C−S|≤1−v²/3 and expands their product. Comparing the corresponding x,x²,x³,x⁴ coefficients against 2Ms gives |G/p_+|^n ≤ exp(−(2/3)T v²) throughout these cells.

On v≤1/4 the same inequalities sharpen: put a=1/2−1/128−1/(12√3)>7/16 and b=2(1−1/48)=47/24. Then the four losses, term by term, are at least v² times a, 1−1/32−1/(256·27), b+3a−ab/16, and 4(1−1/48)(3−1/16), respectively. Compare with 2Ms again, giving exp(−(7/8)T v²). For example the cubic coefficient ratio is (2/7)(b+3a−ab/16)>7/8 using a>7/16.

For v≥1/2, earlier geometry gives U_*≥11/48. Put q=U_*/3∈[11/144,1/2]. AM-GM gives |C|+|S|≤(1−q)^(3/2)+q^(3/2), increasing as q decreases on this interval. At q=11/144, use sqrt(1−q)≤1−q/2 and sqrt(q)<7/25 to find the gap ≥1/12. Also C²+S²≤(1−q)^3+q³ gives gap ≥1/5. Now |D|≤61/24 gives third loss ≥3−(61/24)(11/12) and fourth ≥9−(61/24)². Ratio comparison with 2Ms shows |G/p_+|^n≤exp(−T/6) on this exterior. After normalization its contribution is bounded by π^(3/2)(√2 T)^(3/2) exp(−T/6).

For bad points with 0<x≤10, the earlier first and third losses on their balls give a separate bound exp(−T/8): for x≤1/2 use 4x/(2Ms)≥2/(1+4x+7x²+6x³)≥2/(11/2); for 1/2≤x≤10 use 20x³/(2Ms)≥10/(4+8+7+60)>1/8. Average this exponent with the near-distance exponent −(2/3)T v². Integrating over the eight bad cells and normalizing costs at most (3√2)^(3/2) exp(−T/16).

For the eight good balls improve (A) by using the real part at both ends of an interpolation. The actual log exponent satisfies Re log(G/p_+)≤−(7/8)s v², and its approximation −h_+ v²+O(u) has real part ≤−(3/4)s v²: the coefficient of sin u_1 sin u_2 sin u_3 in O(u) is proportional to iw/p_+, with ratio of absolute real part to modulus ≤1/√2. Indeed arg(w/p_+)∈[−π/4,π/4]. Thus |Re O(u)|≤(6/5√2)s v³. Interpolate the exponential between the actual log and the approximate log, obtaining pointwise error ≤3 T v⁴ exp(−3Tv²/4), using |J|≤3s v⁴ from before. Pairing opposite points then compares the approximate exponent to the Gaussian by |cosh z−1|≤(|z|²/2) exp(|Re z|) (Taylor's integral remainder along the straight line). Use |O(u)|≤6s |u_1 u_2 u_3|, not the radial cubic bound, to get the second pointwise contribution ≤18 T² u_1²u_2²u_3² exp(−3Tv²/4). The mixed moment is π^(3/2)a^−9/2/8 under exp(−a v²). Thus the normalized local total, excluding the tails, is no more than
    2^(3/4)[3(15/4)(4/3)^(7/2)+(18/8)(4/3)^(9/2)]/T <70/T.

For the tails define f(y)=(2/√π)(y+1/(2y))exp(−y²) for y>0. The normalized radial Gaussian mass outside radius y is ≤f(y), by integration by parts and bounding the remaining tail by exp(−y²)/(2y). The gaussian extension cost in the good balls is ≤2^(3/4) f(√T/4); the annulus δ≤v≤1/2 costs ≤2(3√2/2)^(3/2) f(√(2T/3)/4). Therefore total error from the main cosine, for 0<x≤10, is bounded by
    70/T
    + 2^(3/4) f(√T/4)
    + 2(3√2/2)^(3/2) f(√(2T/3)/4)
    + (3√2)^(3/2) exp(−T/16)
    + π^(3/2)(√2 T)^(3/2) exp(−T/6).
For T≥120, each term is decreasing and the sum at T=120 is <3/4 (terms approximately 0.58334, 0.00307, 0.116, 0.00484 and 0.000026, independently upper bounded below). Hence these samples have sign (−1)^j. For x≤1 the displayed formula for Ms shows s≥x/2, since 2Ms/x−M=1+4x+6x²−9x⁴>0 in this range. Since nx≥jπ/2, one has T≥jπ/4. For x≥1, s≥1/3. Together with the x≥10 sign bound when n≥3000, all integer phase samples 153≤j≤floor(n/2)−1 therefore have sign (−1)^j when n≥3000. Counting the final bracket at −∞ gives at least floor(n/2)−153 distinct negative roots in that range. The remaining 153 brackets are not claimed.

For straightforward rational verification at T=120, bound the five displayed terms above by 7/12, 1/250, 3/25, 3/500 and 1/10000, respectively. For the second term use 2^(3/4)<17/10, 2/√π<7/6 (π>3), √120/4<11/4 and its inverse contribution <1/5. For the third use 2(3√2/2)^(3/2)<25/4, 2/√π<23/20 (π>3.1), sqrt(5)+1/(2sqrt(5))<247/100 and e^5>148 (finite positive Taylor sum). Their product divided by 148 is less than 3/25. For the last terms use (3√2)^(3/2)<9 and sqrt(2)<10/7 with π<22/7, and lower bounds on the corresponding exponentials from finite positive Taylor sums. The sum of the five rational bounds is below 3/4.
## Small-x improvement: all integer phase samples j≥31 for n≥3000

For 0<x≤1/10 retain the plus-saddle local argument but use radius δ=2/5. In this region H/s≤√2(1+2r)=√2+2x<5/3, and s≤|h|≤√2 x≤3/20. Thus |E+h v²|≤(5/9)s v⁴ and |O|≤(10/3)s |u_1u_2u_3|≤(13/20)s v³. Therefore |E±O|≤(9/5)s v² on this larger ball, and the log series now gives |J|≤(5/6)s v⁴ after isolating −h v²+O: indeed
    5/9 + [(9/5)²(3/20)]/[2(1−(9/5)(3/20)(2/5)²)] < 5/6.
On this ball the actual real exponent is ≤−(4/5)T v². To check this, repeat the four-loss calculation with 1−|C|−|S|≥(2/5)v² (since 1/2−(2/5)²/8−(2/5)/(3√3)>2/5), and b=2(1−(2/5)²/3) as the D curvature coefficient. The other three loss coefficients are at least 1−δ²/2−δ⁴/27, b+3(2/5)−b(2/5)δ², and 4(1−δ²/3)(3−δ²); their ratios against 2Ms are each ≥4/5. The approximation −h v²+O also has real part ≤−(4/5)s v² since |Re O|≤(13/(20√2))s v³. Interpolation and the paired mixed moment bound now give local error before gaussian extension less than
    2^(3/4)[(5/6)(15/4)(5/4)^(7/2)+(50/9)(1/8)(5/4)^(9/2)]/T < 16/T.
Use the same f(y) as before for tails. For 2/5≤d≤1/2 the earlier (2/3)T d² real decay still holds. Up to d=3/4 the four-loss method gives (1/2)T d²: the individual loss coefficients can use a=1/4 and b=2(1−(3/4)²/3), together with 1−d²/2−d⁴/27 and 4(1−d²/3)(3−d²), bounded at d=3/4 in the appropriate direction. Up to d=1 it gives (1/3)T d²: take first loss coefficient 1/6, second 4/9, third at least 4/3 from 3−|D| alone, fourth at least 16/3. For all these bounds, the corresponding sum of squared sines from the closest centered point still satisfies (1−d²/3)d²≤sum≤d²≤1. The pair term therefore has the indicated sign and gap.
For d≥1 scale each of the two class-wise nearest coordinate boxes down to norm 1 and deduce U_*≥2/3. Then q≥2/9, and 1−|C|−|S|≥1/5 by evaluating the AM-GM bound at q=2/9: (7/9)^(3/2)+(2/9)^(3/2) < 4/5, for example using sqrt(7)<8/3 and sqrt(2)<10/7. The other three gaps are at least 14/27, 3−(5/3)(4/5)=5/3, and 56/9. The resulting exterior decay is exp(−2T/5). Bad balls at x≤1/10 have separate decay exp(−T) by the first loss (their 1−C−S≥1 and Ms≤2x); average with the (2/3)T d² near bound. The balls remain disjoint at the enlarged radius.
Combining the estimates, the total error from cos Ψ is bounded by
    16/T + 2^(3/4) f((2/5)√T)
    + 2(3√2/2)^(3/2) f((2/5)√(2T/3))
    + 2(2√2)^(3/2) f((1/2)√(T/2))
    + 2(3√2)^(3/2) f((3/4)√(T/3))
    + π^(3/2)(√2 T)^(3/2) exp(−2T/5) + 9 exp(−T/2).
The three annulus terms use the 16-cell covering; the outer region uses its volume. At T=40 the total is <9/10 (the individual approximate values are 0.4, 0.00861, 0.22573, 0.17792, 0.03187, 0.00027, and 0.00000002; rational audit script accompanies this note). All bounds decrease for T≥40. Since s≥x/(1+2x)≥5x/6 here and nx≥jπ/2, every j≥31 ensures T≥40. If 1/10≤x≤10 and n≥3000, then T≥250 by s≥min(x/(1+2x),1/2); use the preceding compact bound. If x≥10, use the large-x bound. Thus for n≥3000 and every integer phase sample 31≤j≤floor(n/2)−1, the sign is (−1)^j. This certifies at least floor(n/2)−31 distinct negative roots for all n≥3000. The first 31 intervals remain outside this bound.
