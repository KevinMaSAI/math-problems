# Symmetric unitary bases in odd dimensions

[Paper](../preprints/symmetric-unitaries/paper/paper.pdf) · [Section 2 source](../preprints/symmetric-unitaries/paper/main.tex) · [Lean entry point](MathProblems/SymmetricUnitaryReduction/Main.lean) · [Build and audit](README.md#reproduce)

For every positive odd $n$, the chirped circulant construction with admissible spectra gives an orthogonal basis exactly when $E_{ij}=0$ for every $i<j$. The proof includes composite dimensions. It leaves open whether solutions exist for every odd $n$. The interval certificates through dimension 67 and the quantum-channel corollary remain outside this development.

## Guide to the proofs

| Result | Lean source |
| --- | --- |
| Two-sided unitarity and symmetry | [`mat_transpose`, `mat_mul_conjTranspose`, `mat_conjTranspose_mul`](MathProblems/SymmetricUnitaryReduction/Orthogonality.lean) |
| Exact trace factorization and recovery | [`hs_factor`, `hs_recovery`](MathProblems/SymmetricUnitaryReduction/Factorization.lean) |
| Orthogonality criterion | [`orthogonal_iff`](MathProblems/SymmetricUnitaryReduction/Orthogonality.lean) |
| Dimension of the symmetric subspace | [`finrank_sym`](MathProblems/SymmetricUnitaryReduction/Dimension.lean) |
| Independence, spanning and an indexed basis | [`reduction`, `reduction_basis`](MathProblems/SymmetricUnitaryReduction/Basis.lean) |
| Radical parameters in dimension three | [`three_scalar_offDiagonal`](MathProblems/SymmetricUnitaryReduction/ExplicitThree.lean) |
| Six basis matrices and their Gram matrix | [`three_basis`, `three_gram`](MathProblems/SymmetricUnitaryReduction/ThreeBasis.lean) |
| Comparison with the existing dimension-five proof | [`mat_five_entry_agrees`, `scalar_five_zero`](MathProblems/SymmetricUnitaryReduction/BridgeFive.lean) |
| Phase normalization | [`normalize_pairwise_iff`](MathProblems/SymmetricUnitaryReduction/PhaseNormalization.lean) |
| Even functions and the equal-chirp obstruction | [`rho_characterization`, `pairwiseHS_iff_even_basis`, `common_chirp_obstruction`](MathProblems/SymmetricUnitaryReduction/EvenFormulation.lean) |
| Sum of squared trace norms | [`hs_quantitative`](MathProblems/SymmetricUnitaryReduction/Quantitative.lean) |
| Parameter count and real equations | [`phase_count`, `equation_count`, `scalar_system_iff_real`](MathProblems/SymmetricUnitaryReduction/EquationCount.lean) |

## Definitions and Fourier convention

Let $n$ be positive and write $R=\mathbb Z/n\mathbb Z$.
Here `chi` is Mathlib's positive-exponent standard character:
$\chi(x)=\exp(2\pi i x/n)$, interpreting $x$ as any integer lift.
The spectrum $\mu$ is admissible when $\lvert\mu_l\rvert=1$
and $\mu_{-l}=\mu_l$. We use the normalized positive transform

```text
k_mu(d) = (1/n) sum_l mu(l) chi(l d)
mu(l)   = sum_d k_mu(d) chi(-l d)
```

Translation of a character of the finite additive group shows that its
sum is zero unless it is trivial. For $s\mapsto\chi(as)$, triviality
forces $\chi(a)=1$ by testing $s=1$, hence $a=0$.
There is no cancellation of a nonzero residue $a$ in the ring.
It follows in particular that
$\sum_d k_\mu(d)\overline{k_\nu(d)}
 = n^{-1}\sum_l \mu_l\overline{\nu_l}$.
An admissible spectrum therefore gives energy one and an even $k$;
evenness follows by substituting $l\mapsto-l$.

## Symmetric and unitary matrices

Let $C_{ab}=k_\mu(b-a)$. It is symmetric by evenness. Its two-sided
unitarity follows by expanding the two normalized finite sums and using
character orthogonality. More explicitly, the correlation of the rows
at $a,b$ is
$n^{-1}\sum_l |\mu_l|^2\chi(l(b-a))=\delta_{ab}$.
For the other product, the column correlation gives the corresponding
conjugate formula; symmetry and conjugation also identify the two
computations. This proof uses no square-root convention.

For chirp $c$ and modulation $t$, let
$D_{aa}=\chi(ta+ca^2)$. This diagonal matrix is unitary. Our
`mat c μ t` is $DCD$, with entries

```text
chi(t (a+b)) chi(c (a^2+b^2)) k_mu(b-a).
```

Transposing reverses the factors, leaving $DCD$ unchanged.
In each order of the unitary identity, the two adjacent diagonal
factors cancel; then the circulant factors cancel, then the remaining
diagonal factors.

## Factorization, necessity and sufficiency

The pairing is $\operatorname{tr}(A B^*)=
\sum_{a,b}A_{ab}\overline{B_{ab}}$, linear in the first argument.
For odd $n$, $q=(n+1)/2\pmod n$ satisfies $2q=1$. The map
$(a,b)\mapsto (s,d)=(a+b,b-a)$ has inverse
$(s,d)\mapsto(q(s-d),q(s+d))$; in these coordinates
$a^2+b^2=q(s^2+d^2)$.

Take $r=q$, or any residue satisfying $2r=1$, and set

```text
E(c,c';mu,nu) = sum_d chi((c-c') r d^2) k_mu(d) conj(k_nu(d)).
```

Reindex the trace sum by $(s,d)$ and separate the factors. This gives

```text
HS(M(c,mu,t),M(c',nu,u)) =
  E(c,c';mu,nu) sum_s chi((t-u)s+(c-c')r s^2).
```

This identity uses neither admissibility nor the scalar equations.
For fixed $u$, summing over $t$ kills all terms with $s\ne0$;
the $s=0$ term is $n$. This proves `hs_recovery` and enables
necessity without any quadratic Gauss-sum evaluation. If $i\ne j$
and all the cross-orbit pairings vanish, their sum vanishes and
$nE_{ij}=0$ implies $E_{ij}=0$. Conversely a vanishing scalar
entry forces every cross-orbit pairing to vanish. Conjugating the
entry gives $E_{ji}=\overline{E_{ij}}$, so it suffices to check $i<j$.

On the diagonal $E_{ii}=1$ by Fourier energy, and the remaining
character sum is $n\delta_{tu}$. Together these yield the Gram
matrix $nI$. Pairing an arbitrary zero linear combination
against its $j$-th vector shows that its $j$-th coefficient is
zero. This proves independence. Upper-triangular entries are
independent coordinates for a symmetric matrix; ordering by residue
representatives counts exactly $n(n+1)/2$ coordinates. The family
has this cardinality, hence spans, and `reduction_basis` packages it
as an actual Lean `Module.Basis`. No step assumes that $n$ is prime.

## Exact order three

Set $A=2\sqrt3+\sqrt{15}$, $B=-2\sqrt3+\sqrt{15}$ and
$z(x)=(-3+ix)/(3+ix)$. The denominator has real part 3, hence is
nonzero, and its modulus equals the numerator's. Also $1-z(x)\ne0$
because $1-z(x)=6/(3+ix)$.
Then $(1+2z(x))/(1-z(x))=(-1+ix)/2$. The standard
character at 1 is the primitive cube root $\omega=(-1+i\sqrt3)/2$.
For spectrum $(1,z,z)$, Fourier coefficients are
$((1+2z)/3,(1-z)/3,(1-z)/3)$.

Choose chirps 0 and 1, so $(0-1)q=1$ modulo 3. Since
$AB=3$ and $B-A=-4\sqrt3$, the product of the ratio for $A$ and
the conjugate ratio for $B$ is $1-i\sqrt3=-2\omega$.
Factoring the exact off-diagonal scalar numerator by
$(1-z(A))\overline{(1-z(B))}$ proves it is zero. Conjugation or the
reverse exact numerator proves the other orientation. The two
admissible spectra feed the general theorem and give six concrete
symmetric unitaries and Gram $3I$. This is an exact proof through
the reduction, not a historical priority claim.

## Strengthenings and compatibility

- **Phases.** The transform is linear in a spectrum. Changing it by a
  global phase $\alpha_i$ multiplies $E_{ij}$ by
  $\alpha_i\overline{\alpha_j}$. Multiplication by the conjugate of
  the value at zero preserves admissibility, normalizes the zero
  coordinate to one, and preserves the zero equations.
- **Even vectors.** For $\rho_i(d)=\chi(c_i qd^2)k_i(d)$,
  the phase and kernel are both even and the coordinate pairing is
  $E_{ij}$. An even function is determined by the representative
  $\min(d,(-d)\bmod n)$; these give $(n+1)/2$ coordinates for
  odd $n$. The zero equations are equivalent to the `rho` family
  being an orthonormal basis. Removing the chirp and taking the
  unnormalized negative Fourier transform recovers the spectrum,
  hence gives constant modulus one. Conversely, the transform of an unchirped even vector is even,
  and this constant-modulus condition yields an admissible spectrum by inversion.
- **Quantitative formula.** The $s$-sum in the factorization is
  $n$ times a normalized Fourier coefficient of the unit-modulus
  function $\chi((c-c')q s^2)$, at $t-u$. Summing squared norms
  over all $t$, Parseval and translation give
  $\sum_t |\mathrm{HS}|^2=n^2|E|^2$.
- **Equation count.** For $n=2h+1$ and $m=h+1$, the number of
  independent phase coordinates in a normalized even spectrum
  family is $mh=(n^2-1)/4$. The unordered pairs give
  $2\binom m2=mh$ real equations since a complex value is zero
  exactly when both its real and imaginary parts vanish. The Lean proof covers the counts and the split into real and imaginary parts. It does not define the map on phase coordinates or prove smoothness.
- **Equal chirps.** If chirps agree, Parseval gives the Gram
  matrix $nI$ for the untransformed spectra whenever the desired
  scalar equations hold. Those spectra are a basis of the even
  space. Expand the indicator of zero in that basis: its coefficient
  at spectrum $j$ is $\overline{\mu_j(0)}/n$. Evaluating at
  zero yields $1=m/n$, since $|\mu_j(0)|=1$. This contradicts
  $m<n$ when $n\ge3$. It does not establish that all chirps must
  be distinct.
- **Order five.** The bridge uses the independent earlier exact
  construction, with chirps $(0,2,3)$ and the three spectra
  $(v,1,1,1,1)$, $(1,\omega,\mu,\mu,\omega)$, and
  $(1,\mu,\omega,\omega,\mu)$. The first Fourier transform
  is $\delta_{d0}+(v-1)/5$; for the latter two the old and new
  entry sums agree. Reindexing the old trace Gram along
  `Fin 15 ≃ Fin 3 × ZMod 5` proves orthogonality of the new
  matrix family; necessity recovers all scalar equations. The
  earlier order-five proof has no dependency on this bridge.

## Verification

OpenAI Dot prepared the formalization using [this baseline](https://github.com/KevinMaSAI/math-problems/tree/5effa4c74808a975b1cb1481024e79527df2eb22) with Lean and Mathlib 4.36.0. The [shared audit](Audit.lean) retains the previous 381 targets and adds 140 from this development. The seven new [independent statements](Specification.lean) check the matrix identities, factorization, criterion, basis, squared-norm formula, dimension-three instance and common-chirp obstruction. They use explicit character sums, matrix entries and a separate definition of the symmetric subspace.

The [reproduction commands](README.md#reproduce) run the regression tests, compile the full project and check the allowed dependencies. See the [Lean workflow](https://github.com/KevinMaSAI/math-problems/actions/workflows/lean.yml) for hosted verification.
