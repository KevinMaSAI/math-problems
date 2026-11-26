# Equal column sums in binary arrays with four columns (U(2,4))
## Research status: eventual theorem; all-n question not settled in this report

The problem is for labeled n-by-4 binary matrices, each row of sum at most two, all four column sums equal to k. Set Q_n(t)=sum_k a_{n,k}t^k and Q_0=1. Prove real-rootedness for every n, or supply an exact counterexample. We do not claim interlacing.

## Literature, checked 2026-11-26 UTC

1. https://www.symmetricfunctions.com/realRootedOpenProblems.htm#conjBalancedArrays (displayed date 2026-11-24) calls U(2,4) the first open case, and reports exact tests for 4 ≤ d ≤ 12, n ≤ 40.
2. https://github.com/PerAlexandersson/RealRooted/issues/2005 (public issue body and entire visible activity, no mathematical comments visible) remains open. It reports a local AI-assisted eventual-real-rootedness argument using two endpoint limits and uniform complex saddle estimates, not independently reviewed/formalized. It supplies no numerical threshold and explicitly says the local project is not in the Lean repository. The notes/proof themselves were not located publicly. Therefore we cannot audit their precise estimates, assumptions or indexing. The public matching and DP formulas were read; the matching result alone concerns different matchings for each k. The issue also reports an inconclusive low-order recurrence search, not a nonexistence result.
3. https://github.com/1337isnot1337/solved-conjectures/blob/2f3a0e089bb70041a6d156e53e8431099075b74e/research/alexandersson-balanced-uniform/WIDE.md proves the wide regime d ≥ (n²/2) log(2n), n ≥ 2, uniformly for 1 ≤ r ≤ d. Given unconstrained column counts binom(n,k)^d, the interior mean row sum sits at least d/n below r. A one-sided Hoeffding estimate followed by a union bound gives an interior coefficient at least half the unconstrained count. The resulting adjacent-coefficient ratios are >4 and give alternating signs by dominance of a single term. This uses d growing with n. At d=4 the hypothesis holds only for n=2 among n≥2; n=3 already requires (9/2)log(6)>4. The source links Hoeffding (1963), Theorem 2: https://doi.org/10.1080/01621459.1963.10500830. This is not a proof for the fixed-four problem.
4. Exact-name/scope, coefficient signature, author-local-project and arXiv/web index searches did not locate a complete all-n proof or counterexample; this is a bounded search, not a priority claim. The analytic strategy below overlaps the public description of the earlier local attempt, and no novelty claim is made.
5. Standard complex analysis used below: Fourier inversion of a lattice distribution, the complex Gaussian integral for Re h > 0, Hurwitz, and the genus-zero case of Hadamard factorization for an entire function of finite order <1. For the last fact see https://dlmf.nist.gov/1.10 under Hadamard factorization. The coefficient multiplier used for the left endpoint is proved below instead of assumed.

## Exact counting, two independent implementations

Let F=1+sum x_i+sum_{i<j} x_i x_j. Its 11 terms encode exactly one row each. The factors of F^n are indexed by the labeled rows. Thus a_{n,k}=[x_1^k x_2^k x_3^k x_4^k]F^n. In particular 4k≤2n and equality of column sums k can be realized for k≤floor(n/2) by taking k rows of type 1100, k of type 0011, and zeros elsewhere. The degree is exactly m=floor(n/2), and a_{n,0}=1.

If c_n(a) is the count for a prescribed labeled column vector, c_0(0)=1, all other initial states zero, and c_{n+1}(a)=sum_s c_n(a−s) over the 11 masks s, with negative entries giving zero. Symmetry lets us store one value per sorted target, but the sum still runs over all 11 distinct masks. An orbit is not assigned the sum of counts over its members. In particular, duplicate predecessor orbits occur with their full multiplicities.

Independently use F=(1+x_1+x_2)(1+x_3+x_4)+x_1x_2+x_3x_4. Take k−i rows carrying x_1x_2, k−j carrying x_3x_4, and h=n−2k+i+j of the product type, for 0≤i,j≤k. There are n! / ((k−i)!(k−j)!h!) choices of those labeled sets. In the h remaining rows, choose i occurrences of x_1 and i occurrences of x_2 in mutually disjoint rows; independently choose j occurrences of x_3 and j of x_4, also in mutually disjoint rows within their pair. The number is multinomial(h;i,i,h−2i) multinomial(h;j,j,h−2j). Their product with the previous multinomial, summed for |i−j|≤n−2k, gives the coefficient. This split neither omits singletons nor double-counts the same two-element row. Code: exact_counts.py. The Q_2 and Q_4 examples are reproduced; exact computations and root counts are in experiment*.txt. The integer remainders in the Sturm test are positively scaled, so they have the rational remainder signs. The gcd degree and variation difference certify simplicity and the number of distinct real roots.

## Proof draft: all roots are simple negative for sufficiently large n

This is an asymptotic theorem with no effective numerical cutoff given here. In particular, it must not be combined with the finite tests to claim all-n real-rootedness.

### 1. Integral and saddle points

Put x_1=w exp(i(a+b+c)), x_2=w exp(i(a−b−c)), x_3=w exp(i(−a+b−c)), x_4=w exp(i(−a−b+c)). The three linear conditions forced by integrating (a,b,c) uniformly on the three-torus are exactly equality of all exponents. Thus Q_n(w^4) is the torus average of
    G(w,a,b,c)^n,   G=1+4w(C−iS)+2w²D,
where C=cos a cos b cos c, S=sin a sin b sin c, D=cos(2a)+cos(2b)+cos(2c).
At w=r exp(iπ/4), r>0, put p=1+4w+6w² and h=(2w+4w²)/p. The squared modulus is
    1+4√2 r(C+S)+16r²(C²+S²)+8√2 r³D(C−S)+4r⁴D².    (1)
For (u,v,z)=(cos²a,cos²b,cos²c), (|C|+|S|) ≤1 by Cauchy–Schwarz on the third angle, since uv+(1−u)(1−v) ≤1. Equality requires u=v=z=0 or u=v=z=1. Hence C+S≤1, C²+S²≤1, D(C−S)≤3, and D²≤9. Each term in (1) achieves its upper bound at C=1 or S=1. These are the only maximizing points, in two sets of four. They give p and its conjugate (replace w by −iw for S=1). The other points where |D|=3 have C=−1 or S=−1, also four of each; these are not maxima but their loss relative to the maximum is small as r tends to infinity.

Uniform estimate, for n min(r,1)≥1:
    Q_n(−r⁴)=A_n(r) { cos Ψ_n(r) + E_n(r) },
    Ψ_n(r)= n arg p − (3/2) arg h,
    A_n(r)= 8 π^(3/2) |p|^n / ((2π)^3 (n|h|)^(3/2)),
    |E_n(r)| ≤ B [(n min(r,1))^(−1/2) + 1_{r≥1} exp(−b n/r)].     (2)
Here B,b>0 are independent of n,r. To prove (2), take disjoint equal small balls about the 16 special torus points; distances within balls are Euclidean in local coordinates u. At a good point with C=1, Taylor expansion gives G/p=1−h|u|²+O(min(r,1)|u|³). The same expansion with conjugates holds at S=1. Indeed, C=1−|u|²/2+O(|u|⁴), S=O(|u|³), D=3−2|u|²+O(|u|⁴). Higher derivatives of the r and r² terms divided by |p| are uniformly O(min(r,1)); |p| is comparable to (1+r)². Re h and |h| are both comparable to min(r,1). For Re h this follows from the positive real and imaginary components of numerator and denominator, and the limits h/r→2 exp(iπ/4) at 0 and h→2/3 at infinity. Thus the logarithm in a sufficiently small fixed ball is −h|u|²+R with |R|≤C_1 min(r,1)|u|³, and the radius can be chosen so that |R|≤(Re h)|u|²/2. Using |e^z−1|≤|z|e^{|z|} gives a local error at most
    O(|p|^n n min(r,1) integral_R³ |u|³ exp(−c n min(r,1)|u|²) du)
    = O(|p|^n (n min(r,1))^−2).
Extending each complex Gaussian to R³ adds an exponentially small normalized tail, and gives integral π^(3/2)/(nh)^(3/2) with the branch in the right half-plane. Each good point of the same sign contributes the same amount.

For r≤1, away from all good balls, the loss 1−C−S has a positive minimum by compactness. The first nonconstant term in (1), with all other losses nonnegative, bounds |G/p|^n by exp(−cnr). For r≥1, away from all 16 balls the loss 9−D² has a positive minimum and gives exp(−cn). At a bad point, D(C−S)=−3 and it stays bounded strictly below 3 in the fixed ball; also 9−D²≥c|u|² there by Taylor expansion. These two separate losses in (1) give exp(−cn/r−c'n|u|²); integrated and divided by the main normalized volume O(n^−3/2), this is O(exp(−cn/r)). The first two exponential tails are absorbed by the inverse-square-root error, establishing (2).
 
The phase is increasing for all sufficiently large n, uniformly in r. For b_0=2√2, the derivative of arg p is
     (b_0+12r+6b_0 r²) / ((1+b_0 r)^2+(b_0 r+6r²)^2).
It is positive, tends to b_0 at zero, and is asymptotic to (√2/3)r^−2 at infinity. The derivative of arg h is bounded at zero and O(r^−2) at infinity, by its rational expression with h/r nonzero at zero and h finite nonzero at infinity. The ratio of derivatives is therefore bounded, including both ends. The phase increases from −3π/8 to nπ/2. Consequently all admissible integer levels jπ determine unique positive points r_{n,j}, with signs (−1)^j whenever the right side error in (2) is <1.

### 2. The zero-end scaling

Locally uniformly in the complex t-plane,
    Q_n(z/n⁴) → L(z)=sum_{k≥0} z^k/(k!)⁴.
For fixed k, the arrays with 4k distinct nonzero rows give (n)_{4k}/(k!)⁴. The other arrays have at most 4k−1 occupied rows, so count O_k(n^(4k−1)). Also a_{n,k}≤binom(n,k)^4≤n^(4k)/(k!)⁴ by dropping the row cap. This gives uniform tails on any fixed disk.

All the zeros of L are simple and negative. To see this, define L_M by dividing its kth coefficient by product_{j=1}^M(1+k/j). For integers k≥0,
    lim_{s→∞} s^−k product_{j=M+1}^s (1+k/j)
     = 1/[k! product_{j=1}^M (1+k/j)].
For j≥1, T_j=((x d/dx)+j)/j preserves polynomials with all roots nonpositive: T_j f is the derivative of x^j f divided by j x^(j−1), and Rolle applies. Positive scaling of x also preserves them. Apply the limiting coefficient operator just displayed to (1+x/d)^d, together with two more such operators with M=0. First send s→∞ at fixed d, then d→∞. The coefficient bound 1/(k!)⁴ gives locally uniform convergence. The limits L_M (including L_0=L) have only negative zeros by Hurwitz, since the constant term is 1. They have order at most 1/4 by the bound sum R^k/(k!)⁴≤exp(4 R^(1/4)), taking the diagonal terms in the fourth power of the exponential series. Genus-zero Hadamard factorization therefore writes each as product(1+x/a), a>0, with a nonempty zero set (because it is nonconstant) and sum(1/a)<∞. At any real x not a root, (xf'/f)'=sum a/(x+a)^2>0. Hence T_j f has only simple zeros away from those of f, and at any root x_0<0 of f of multiplicity M_0, T_j reduces that multiplicity by exactly one (for M_0=1 it is not a zero of T_j f). As L=T_1...T_M L_M, a repeated root −a of L would force multiplicity ≥M+2 in L_M for every M. By its product, L_M(a)≥2^(M+2), contradicting L_M(a)≤L(a).

The following anchors count the left zeros without assuming an asymptotic zero index. Let R_J=(Jπ+3π/8)/(2√2). For all sufficiently large integers J, L has exactly J zeros in |z|<R_J^4 and none on the boundary. In fact L(w^4) is the torus average of exp(4w(C−iS)), by the same constant-term filter and expansion of the four exponentials. For w=R exp(iα), 0≤α≤π/4, write
    L(w^4)=c_* w^(-3/2) exp(4w) [1+ω+O(R^(-1/2))],
    ω=exp(3iπ/4) exp(4w(−i−1)),
where c_*>0 and the error is uniform. For α≥π/8 the two good sets C=1 and S=1 give the Gaussian factors (2w)^(-3/2) and (−2iw)^(-3/2), respectively: both quadratic coefficients have real part ≥cR after multiplication by R, and the cubic error is bounded exactly as in (2). Outside their balls, since cos α≥sin α≥0, the strictly positive gap in C_+ + S_+ away from those balls gives exponential loss relative to exp(4R cos α). For α≤π/8 there is a unique maximizing set C=1 with a uniform gap outside its balls, by the same inequality and strict cos α>sin α. There is then only one Gaussian, and the omitted second expression ω is exponentially small in R on that interval. This proves the formula.

For R=R_J, the leading factor along 0≤α≤π/4 has continuous argument 4R sin α−(3/2)α, starting at 0 and ending at Jπ. In the strip π/4−α≤R^(-2/3), arg ω modulo 2π is O(R^(-1/3)): its phase is 3π/4−4R(cos α+sin α), equals −2Jπ at the endpoint, and has zero derivative there. Thus Re ω≥0 throughout the strip for large R. Outside it, |ω|≤exp(−c R^(1/3)). It follows that the bracket stays in the open right half-plane, and is positive real at the two ends because L and the leading factor are real there. It contributes zero net change of argument. On the other hand, by the genus-zero product of L, the argument change on the upper semicircle |z|=R_J^4 is exactly π times the count of zeros in its interior: each factor (1+z/a) contributes π if a<R_J^4 and zero if a>R_J^4, by continuity in the upper half-plane and uniform convergence of the log tails for a large. There are no boundary zeros because every zero is negative and the bracket never vanishes there. This identifies the count J.

### 3. Infinity-end scaling and both parities

Let m=floor(n/2), ε=n−2m, and W_n(z)=sum_{j=0}^m (a_{n,m−j}/a_{n,m})(3/(2n))^(4j) z^j, for n≥1. Along each parity,
    W_n(z) → H_ε(z) = (2ε)! sum_{j≥0} z^j/(4j+2ε)!           (3)
locally uniformly. Here is a counting proof. With j fixed put d=4j+2ε; an array at that index has exactly d units of unused row capacity. If Z rows are zero, s=d−2Z are singletons and p=n−s−Z are pairs. In the Hadamard coordinates above, a uniformly chosen pair has difference vector 2V, where V is uniform on {±e_1,±e_2,±e_3}; a uniformly chosen singleton has difference vector U uniform on the four sign triples of product +1. Conditional on the rows of each type, the number of balanced arrays is
    binom(n;s,Z,p) 4^s 6^p Pr[V_1+...+V_p = −(U_1+...+U_s)/2],
averaging over the s singleton draws. The offset is integral since s is even. Each U has coordinate sum ≡−1 mod 4, so the sum of coordinates of the offset is ≡s/2 mod 2. This equals p mod 2 because d≡2n mod 4 and p=n−s−Z. Thus all these offsets are in the correct parity class.

For this walk the probability of any offset is ≤C(p+1)^−3/2. For fixed integer offset with matching parity it is asymptotic to c_0 p^−3/2 with the same c_0>0, uniformly over any finite set of offsets. Proof: Fourier inversion with characteristic function χ=(cos θ_1+cos θ_2+cos θ_3)/3. Its modulus is <1 outside small balls about 0 and (π,π,π) on the torus; both balls give a Gaussian by χ=1−|θ|²/6+O(|θ|⁴) at 0 and the exact negation at the second ball. The upper bound follows by integrating exp(−cp|θ|²) on each ball, and the asymptotic follows by rescaling, dominated convergence, and addition of the equal leading terms (the parity condition makes their phases agree). Thus for fixed d the term with Z=0 dominates, and
    a_{n,m−j} ∼ c_0 6^n n^(d−3/2) (2/3)^d / d!.
The contribution of any Z>0 loses a factor n^Z from the multinomial and has the same walk upper bound. Taking the ratio against d=2ε gives the coefficients of (3).

For uniform domination, the same upper bound and the asymptotic lower bound at the top coefficient bound each scaled coefficient, for all sufficiently large n, by a constant times
    (1+d)^(3/2) sum_{Z=0}^{floor(d/2)} (3/8)^Z / ((d−2Z)! Z!).
Indeed, the factor (n/(p+1))^(3/2) is bounded when p≥n/2, and if p<n/2 then d≥s+Z>n/2. The remaining factor n^−Z can be bounded by 1. The sum is the dth coefficient in exp(u+(3/8)u²), which is entire and therefore summable after multiplication by any fixed exponential weight and the polynomial factor. This proves compact convergence in (3).

On the negative real axis, parametrize by z=−4 y⁴, y>0, and use w=(1+i)y so w⁴=z. The identities (cosh w+cos w)/2=cosh y cos y and (cosh w−cos w)=2i sinh y sin y give
    H_0(−4y⁴)=cosh y cos y,   H_1(−4y⁴)=sinh y sin y/y².
These identities follow by expanding series (for H_1 the expression is (cosh w−cos w)/w²). Both equal 1 at y=0 by continuity. For integer K≥1, each has K simple negative roots between 0 and −4[(K+ε/2)π]^4: the positive y roots are (j+1/2)π with j≥0 for ε=0 and jπ with j≥1 for ε=1. The endpoint is not a root.

### 4. Connecting the ranges

Pick J and K large fixed positive integers. Let r_L(n) be the point where Ψ_n=Jπ and r_R(n) the point where Ψ_n=(m−K)π, for n sufficiently large that these levels are ordered and admissible. Then
    n r_L(n) → R_J,
    n/r_R(n) → (3/√2)(K+ε/2)π
on each parity. To justify the first, substitute r=R/n into Ψ_n, which tends to 2√2 R−3π/8, and bracket by constants R just below and above R_J using monotonicity. For the second, substitute r=n/A and use arg p=π/2−√2/(3r)+O(r^−2), arg h→0, to bracket similarly. Choose J,K sufficiently large that the right side of (2) is <1/2 on the full interval [r_L(n),r_R(n)] for all sufficiently large n, using the two displayed limits. The consecutive integer-level sign samples give m−K−J distinct negative roots between −r_R(n)^4 and −r_L(n)^4.

The left limit, simple roots and its exact anchor count give at least J distinct real roots between −r_L(n)^4 and 0: take disjoint compact negative real intervals around its J simple zeros, inside the limiting open range, and use sign changes and compact convergence in the scaled coordinate. The right limit gives at least K distinct real roots at t<−r_R(n)^4: the reciprocal coordinate is z=(2n/3)^4/t, and its anchor tends to −4[(K+ε/2)π]^4, as follows from the right limit above. Use disjoint negative real sign intervals entirely between this limiting anchor and 0 for each parity. Together the three disjoint ranges give m roots, exhausting the degree and proving simplicity. Constants n=0 and n=1 were not invoked in this eventual proof, and have no roots.

## Audit and remaining work

- Scope check: the integral annihilates exactly three independent differences, retaining only k common to all four columns, with weight w^(4k). It contains 1, singletons and pairs, and no others. The degree count uses labeled rows (and all columns are distinct).
- Saddle check: all four terms of the modulus loss in (1) are nonnegative separately. At large r there are eight *nonmaximal* torus points that cannot be dropped with a uniform fixed gap; the separate cubic term controls them on the scale n/r. At small r the relevant scale is nr, not n alone. No claim of a uniform estimate for all r at fixed n with small absolute error.
- Index check: the argument change gives the *exact* left index, rather than using an oscillation asymptotic to guess it. The right truncation differs in odd and even n; parity checked for every array type. Every interval contributing a distinct root is disjoint from the other two ranges; no conclusion ever requires a perturbation to split a multiple root.
- Single-row stability shortcut fails: F(x,x,x,x)=1+4x+6x² has discriminant −8. Thus F itself is not real stable; this says nothing directly about Q_n. Neither substituting x_1=...=x_4 nor citing common coefficient operators implies balanced extraction preserves roots.
- Main missing piece: numerical error bounds, numerical J,K, and an explicit N for which the endpoint convergence and phase bounds can be guaranteed and the remaining finite interval can be exhaustively covered. The existence proof above does not provide such a usable threshold. Do not infer that the unknown threshold lies at or below the exact tests. We did not solve the all-n problem.
- Promising next action: quantify local Taylor and modulus losses in (2) with explicit constants; tighten endpoint errors by estimating the scaled integrals on the same torus, rather than bounding cancellation with the sum of absolute series coefficients. This offers a chance of a moderate threshold. In parallel, explore whether a real-rootedness preserving operator acts on the two-pair multinomial formula; no such operator has been proved.

No external contact, publication, posting, or payment. This is a private research draft.
