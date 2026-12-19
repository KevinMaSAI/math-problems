"""Finite consistency checks for the paper. Python 3.10+ standard library only.
These checks do not prove any asymptotic statement or any height inequality.
Run from the repository root with python checks.py.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod, factorial, gcd, isqrt

if not __debug__:
    raise SystemExit("Do not disable assertions.")


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x*y
    return r


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in A[1:]])
               for i, x in enumerate(A[0]))


def targets():
    # The polynomial coefficient at degree k multiplies U^k V^(q-2-k).
    total = 0
    for n in range(2, 6):
        for inf in (False, True):
            q = n + int(inf)
            if q < 3:
                continue
            for r in combinations(range(-3, 5), n):
                T = [(a, 1) for a in r] + ([(1, 0)] if inf else [])
                basis = []
                z = F(9, 2)
                for j in range(1, q):
                    c = r[0] - r[j] if j < n else -1
                    P = [c]
                    for i, L in enumerate(T):
                        if i != 0 and i != j:
                            P = mul(P, L)
                    basis.append(P)
                    num = sum(t*z**k for k, t in enumerate(P))
                    den = prod(a+b*z for a, b in T)
                    assert num/den == T[j][1]/(T[j][0]+T[j][1]*z) - 1/(r[0]+z)
                assert det(basis) != 0
                total += 1
    print("Moving-target bases and differential identities:", total)


def cross():
    total = 0
    for r, s, t in product(range(2, 29), repeat=3):
        u, v = (r*s-1)*(s*t-1), (r*s*t-1)*(s-1)
        R = [1, r, r*s, r*s*t]
        def eta(i, j):
            return F(R[j]-R[i], (7+R[i])*(7+R[j]))
        assert eta(0, 2)*eta(1, 3)/(eta(0, 3)*eta(1, 2)) == F(u, v)
        g = gcd(r*s-1, t-1)*gcd(r-1, s-1)*gcd(s*t-1, r-1)*gcd(t-1, s-1)
        assert g % gcd(u, v) == 0
        total += 1
    print("Cross-ratios and four-factor gcd bounds:", total)


def digits():
    total = 0
    for w in ((1, 2, 3, 4), (2, 6, 12), (5, 7, 11), (2, 4, 16, 32)):
        for Q in range(2, 8):
            d = []
            for i, a in enumerate(w):
                # Walls Q*t*w_j integral just at t=1/(Q*a).
                d.append(tuple(int(b % a == 0) for b in w))
                assert d[-1][i] == 1 and not any(d[-1][:i])
            residues = {tuple(sum(c[j]*d[j][i] for j in range(len(w))) % Q
                              for i in range(len(w)))
                        for c in product(range(Q), repeat=len(w))}
            assert len(residues) == Q**len(w)
            total += 1
    print("Triangular digit changes, including composite moduli:", total)


def normalization():
    # Test with genuine pairs and triples, including negative shifts.
    total = 0
    for A in range(-5000, 5001):
        if not A:
            continue
        hit = [n for n in range(1, 16) if (v := factorial(n)+A) > 0 and isqrt(v)**2 == v]
        if len(hit) < 2:
            continue
        a = hit[0]
        G = gcd(factorial(a), A)
        g = max(i for i in range(1, isqrt(G)+1) if G % (i*i) == 0)
        s = G//(g*g)
        u, v = A//G, factorial(a)//G
        assert gcd(s, v) == 1
        for n in hit:
            R = factorial(n)//factorial(a)
            m = isqrt(factorial(n)+A)
            assert m % (g*s) == 0 and (R-1) % s == 0
            assert u+v*R == s*(m//(g*s))**2
        total += 1
    print("Shifts with at least two tested indices in the sample:", total)


if __name__ == "__main__":
    targets()
    cross()
    digits()
    normalization()

