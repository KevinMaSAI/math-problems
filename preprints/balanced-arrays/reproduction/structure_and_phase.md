# Second pass: explicit phase monotonicity and a structural decomposition

## Phase monotonicity is exact, not just eventual

Let a=√2; p=(1+2ar)+i(2ar+6r²) and let B=2w+4w², so h=B/p. Differentiating the principal argument of B=2w(1+2w) gives a/(1+2ar+4r²). The derivative of arg p exceeds this: putting the positive denominators over a common denominator, the difference has the sign of
    (2+6ar+12r²)(1+2ar+4r²) − ((1+2ar)²+(2ar+6r²)²)
    = 1+6ar+28r²+24ar³+12r⁴ > 0.
Thus (arg h)'<0 and Ψ_n'(r)>0 for all r>0 and all n≥0. This removes one non-effective assumption in the proof. It does not replace the uniform small-error requirement.

## Fixing singleton multiplicities gives real-rooted pieces

This uses the original row cap. Fix the numbers h_1,...,h_4 of the four singleton types; write s=sum h_i. Odd s cannot give equal column sums. Suppose s is even and let δ=−sum h_i U_i/2 in the Hadamard coordinates, with the U_i the four singleton sign vectors. Put D=sum |δ_i|. To match δ, the two opposing pair multiplicities on axis i must be ℓ_i and ℓ_i+|δ_i|, with the larger one on the appropriate side. The total pair count is D+2ℓ where ℓ=sum ℓ_i. The base common column sum k_0=(s+2D)/4 is an integer: each U_i has coordinate sum −1 mod 4, so D≡sum δ_i≡s/2 mod 2. Put q=n−s−D; if q<0 there are no arrays of this type. Otherwise the number of zeros is q−2ℓ.

Write f_d(x)=sum_{j≥0} x^j/(j!(j+d)!) for integer d≥0, and F_delta(x)=product_i f_{|δ_i|}(x)=sum C_ell x^ell. The labeled row multinomial gives the contribution of these fixed singleton counts to Q_n as
    [n! / (q! product h_i!)] t^(k_0) sum_{ell≥0} C_ell (q)_{2ell} t^ell ,
where the falling factorial vanishes for 2ell>q. This uses every allowed pair type, with no factor of two when δ_i=0.

Every such contribution is real-rooted. For completeness, multiplying the kth coefficient of exp(x) by 1/(k+d)! is a locally uniform limit of multiplying by
    s^(-k) product_{j=d+1}^s (1+k/j) / d!,
using the same degree-operator proof as for L_M, initially on (1+x/N)^N. The coefficient bounds give the locally uniform limits at N→∞. Hence every f_d has only negative zeros. Its growth is bounded by exp(2√|x|) since its coefficients are ≤1/(j!)². The genus-zero factorization gives F_delta(x)=C_0 product_l (1+α_l x), with α_l>0 and sum α_l<∞. For each finite product, the differential operator F_delta(−∂²) is a product (up to a positive scale) of operators 1±√α_l ∂. Each preserves real-rootedness on real polynomials: at a nonreal point the log derivative f'/f of a real-rooted polynomial has strictly nonzero imaginary part unless f is constant, so f+c f' cannot vanish there for real c≠0. The infinite product acts on x^q by only finitely many derivatives in the series, or equivalently by coefficientwise limits of the finite-product actions, and preserves real-rootedness by Hurwitz. The result is
    F_delta(−∂²)x^q = x^q sum_{ell≥0} C_ell (q)_{2ell}(−1/x²)^ell.
Any nonzero nonnegative or nonreal zero of the polynomial on the right in t=−1/x² would yield a nonreal x zero. Its constant term C_0 is positive. The additional factor t^(k_0) contributes only zero roots.

The actual Q_n is a SUM of these pieces. This is not a proof that their sum is real-rooted; an interlacing or another summation theorem would be needed. The pieces have differing degrees and differing zero multiplicities. For example, for n=8 the no-singleton piece has degree 4 and the piece where each singleton occurs twice is a monomial of degree 2. A common interlacer in the usual one-degree-apart convention cannot simply be posited for the full collection. No compatibility claim made.
