"""Rational certificates for the signs and margins of the first 30 samples."""
from fractions import Fraction as F
from math import isqrt

def exp_bounds(u, N=280):
    assert 0 <= u < N+2
    a=b=F(1)
    for i in range(1,N+1):
        a *= u/i
        b += a
    return b, b + a*u/(N+1)/(1-u/(N+2))

def s_lo(n):
    d=10**6
    n=F(n)
    return F(isqrt(n.numerator*d*d//n.denominator),d)

def L_pairs(q,p,K=160):
    # Terms (-R^4)^k/(k!)^4. Return two successive sums, which
    # bracket L since the omitted positive magnitudes are decreasing.
    den,num=p**4,q**4
    f=v=w=1
    for k in range(1,K+1):
        f*=den*k**4
        w*= -num
        v=den*k**4*v+w
    assert den*(K+1)**4>num
    f1=f*den*(K+1)**4
    v1=den*(K+1)**4*v-num*w
    return F(v,f),F(v1,f1)

if __name__=="__main__":
    for j in range(1,31):
        q,p=111*j+42,100
        R=F(q,p)
        m=min((-1)**j*y for y in L_pairs(q,p))
        _,E=exp_bounds(F(283,100)*R)
        scaled=20*R*s_lo(R)*m
        assert scaled>E,(j,float(scaled/E))
        print(j, q, p, scaled.numerator*E.denominator*1000//(scaled.denominator*E.numerator))
    print("All 30 sign margins strictly exceed exp(2*sqrt(2)*R)/(20*R^(3/2)).")
