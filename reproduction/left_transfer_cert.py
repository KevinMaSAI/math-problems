"""Rational certificate for transfer of the first 30 signs."""
from fractions import Fraction as F
from left_effective_margins import exp_bounds, s_lo, L_pairs
from audit_bulk_constants import rt, h, f, em, PIL

def bound(R, n, shifted=False):
    tq=2*rt(2)[0]
    q=tq*R # lower bound for 2 sqrt(2) R
    R32=h(R,3)
    gm=1/h_lower(PIL*tq*F(37,100),3)
    bm=R32/(6*PIL**2)*em(q)
    a1=2/h_lower(PIL*tq/4,3)*f(q/16)
    a2=2/h_lower(PIL*tq/6,3)*f(3*q/32)
    ext=R32*em(q/5)
    im=min(R32,gm+bm+a1+a2+ext)
    if not shifted:
        de=2*R**2/n+22*R**3/n**2
        return im*de*exp_bounds(de)[1]
    B=27*R**3/n**2
    u=R**2/n
    # Use the better of two bounds.  The small-R sup bound is useful.
    inside=gm*(8*u*3/(2*F(37,100)*q)+B)*exp_bounds(u/4+B)[1]
    outside=(bm+a1+a2+ext)*(7*u+B)*exp_bounds(2*u+B)[1]
    sup=R32*(7*u+B)*exp_bounds(2*u+B)[1]
    return min(sup,inside+outside)

def h_lower(q,k):
    return rt(q**k)[0]

def certify(n, shifted=False):
    estimates=[]
    for j in range(1,31):
        q,p=111*j+42,100
        R=F(q,p)
        m=min((-1)**j*y for y in L_pairs(q,p))
        _,E=exp_bounds(F(283,100)*R)
        ml=m*R*s_lo(R)/E
        e=bound(R,n,shifted)
        ratio=e/ml
        estimates.append((ratio,j))
    lim,j=max(estimates)
    print('n',n,'shifted',shifted,'worst j',j,'ratio ceiling per mille',
          (lim.numerator*1000+lim.denominator-1)//lim.denominator)
    return lim < 1

if __name__=='__main__':
    import sys
    if len(sys.argv)==1:
        assert certify(10000)
    else:
        n=int(sys.argv[1])
        assert certify(n,'--shifted' in sys.argv)
