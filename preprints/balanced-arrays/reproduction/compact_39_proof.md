# Numerical bulk sign certificate: n≥384 and j≥39

Let x=√2 r, T=n Re h_+, and use the definitions in explicit_bulk_bounds.md. The preliminary estimates in this note replace the numerical thresholds (not the geometry/phase formulas) of that document. We show that all phase levels jπ for 39≤j≤floor(n/2)−1 are certified when n≥384. This shift is essential for a finite bridge, because only the first 38 signs then need exact coefficient work.

## 1. Sharper plus-saddle bounds

In fact H/s≤√2 for the good saddles for every x>0, where s=Re h_+, H=(√2 x+2x²)/|p_+|. Indeed M=|p_+|²=1+4x+8x²+12x³+9x⁴ and Ms=x(1+4x+7x²+6x³). The squared bound follows from
    (2+6x+4x²) M ≤ 2(1+4x+7x²+6x³)²,
whose difference is 2x+16x²+48x³+72x⁴+66x⁵+36x⁶. Here (√2+2x)²≤2+6x+4x².

Use concentric balls of radius 2/5 around all 16 points. As in explicit_bulk_bounds.md, write log(G/p_+)=−h_+v²+O(u)+J(u), where O(u) is the exact odd piece of G/p_+, and v=|u|. The sharpened coefficient bound gives
    |E+h_+v²| ≤ (√2/3)s v⁴,    |O(u)|≤2√2 s |u_1u_2u_3|≤(11/20)s v³.
Consequently |E±O|≤(7/4)s v²≤14/75, since s≤2/3. The log bound yields |J|≤(7/4)s v⁴: it suffices that
    √2/3 + [(7/4)²(2/3)]/[2(1−14/75)] < 7/4.
If x≤1/4, use s≤√2 x<9/25 to improve the same estimate to |J|≤(11/10)s v⁴. Indeed use (7/4)(9/25)(2/5)² instead of 14/75 in the denominator, and 9/25 instead of 2/3 in the numerator.

The real part of the actual log is at most −(4/5)s v² on these balls by the same four-loss comparison already recorded at radius 2/5 (it does not require x small). The approximating exponential −h_+v²+O has the same real-part bound: |Re O|≤(11/(20√2))s v³. Apply the exponential interpolation and the odd-pair cancellation as before. Integrating the mixed moment u_1²u_2²u_3² gives the local relative-error bound excluding gaussian extension
    (2^(3/4)/T)[J_0 (15/4)(5/4)^(7/2) + (1/2)(5/4)^(9/2)],
where J_0=7/4 for all x, or J_0=11/10 for x≤1/4. This is <27/T or <18/T, respectively. The main gaussian extension and the genuine exterior outside all radius-2/5 balls have combined relative bound
    W(T) = 2^(3/4) f((2/5)√T)
       + 2(3√2/2)^(3/2) f((2/5)√(2T/3))
       + 2(2√2)^(3/2) f((1/2)√(T/2))
       + 2(3√2)^(3/2) f((3/4)√(T/3))
       + π^(3/2)(√2 T)^(3/2) exp(−2T/5),
as proved earlier by splitting the distances at 2/5, 1/2, 3/4 and 1. Here f(y)=(2/√π)(y+1/(2y))exp(−y²). Each term is decreasing for T≥40.

## 2. Bad saddle bounds in the compact region

In any bad ball of radius 2/5, 1−C−S≥1 and D(C−S)≤−2. E.g. in a cosine bad ball, |C|≥1−v²/2, |S|≤v³/(3√3), and D≥3−2v², giving the sign and stated numerical bounds. The other case is conjugate. For x≤1/2 the first loss alone gives exp(−T/8) or better; for 1/2≤x≤10 the cubic loss gives the same bound since 10/(4+8+7+60)>1/8. If x≤1/4, 4x/(2Ms)≥64/81>3/4 using the first loss, giving exp(−3T/4). Average the appropriate exponent with the curvature exponent −(2/3)T v²; integrate the resulting Gaussian over eight cells and normalize. The respective contributions are ≤9exp(−T/16) or ≤9exp(−3T/8). Hence:
- for 0<x≤1/4 and T≥40, the error from the good cosine is bounded by 18/T+W(T)+9exp(−3T/8)<19/20;
- for 1/4≤x≤10 and T≥60, it is bounded by 27/T+W(T)+9exp(−T/16)<4/5.
Both last inequalities are evaluated at the lower endpoint, with rational arithmetic in audit_compact_39.py.

## 3. x≥10, keeping all four signed saddle groups

Here s=Re h for either good or bad groups is at least 9/20, at most 3/4. As shown earlier the ratios for the minus case are between 1/2 and 3/4, while the plus case uses x/(1+2x)≥10/21. Both have |h|/s≤101/100: arg h_+≥0 and ≤π/2−arg p_+≤2/(3x)≤1/15, while B_- and p_- are both within 1/14 of the positive imaginary direction in the second quadrant. Thus |arg h|≤1/14, and cos(1/14)≥1−1/(2·14²)>100/101. The minus bound H/s≤5/3 follows from H≤(√2 x+2x²)/(3x²−2x) and s≥1/2. The same bound holds for plus by section 1. For both groups the singleton odd coefficient 4r/(|p|s)≤1/4 using |p|≥(14/5)x² and s≥9/20. Thus |E+h v²|≤(5/9)s v⁴, |O|≤s|u_1u_2u_3|/4≤s v³/20 and |E±O|≤(9/8)s v². The log bound gives |J|≤(9/8)s v⁴, since
    5/9 + [(9/8)²(3/4)]/[2(1−(9/8)(3/4)(2/5)²)] < 9/8.
Both exact and approximating logs thus have real part ≤−(4/5)s v², using (1/20)(2/5)+(9/8)(2/5)²=1/5. The interpolation and mixed-moment estimate bounds local error before gaussian extension by
    (101/100)^(3/2)[(9/8)(15/4)(5/4)^(7/2)+(1/256)(5/4)^(9/2)]/(ns) < 10/(ns).
At any interior phase node j≤floor(n/2)−1 the amplitude ratio Δ for the two bad groups is <1/10 by effective_bounds.md. In both groups ns≥(9/20)n. At n≥384 let T_0=172; all tails use T≥T_0, with W measured relative to the good Gaussian and the extra bad Gaussian tails incurred at most at factor 1/10 of their common uniform bound. The entire cosine error is at most
    (11/10)(10/T_0+W(T_0))+1/10 < 1/5.
This includes the bad cosine itself and the true exterior outside all balls, so no exponential separation of upper/lower saddles has been assumed without proof.

## 4. Use at j≥39
If x≤1/4, s≥x/(1+2x)≥(2/3)x and jπ=Ψ≤2nx, so T≥jπ/3>40 at j≥39. If 1/4≤x≤10, s≥1/6 and n≥384 implies T≥64. For x≥10 use Section 3. Thus sign (−1)^j at every claimed phase node. The leading-coefficient sign can finish the last bracket on the negative real axis. A finite early-phase certificate still has to match these nodes in the correct order.
