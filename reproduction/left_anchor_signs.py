"""Certify alternating signs of L(-R^4) at rational approximations to R_j.
The phase only chooses the point. The power series bound is all integer.
"""
from math import pi, sqrt
from sys import argv
from time import perf_counter

def exact_sign_L(q,p):
    num,den=q**4,p**4
    u=v=1
    for k in range(1,10*q//p+100):
        u*= -num
        v=den*k**4*v+u
        if k>q//p and den*(k+1)**4>num:
            nxt=den*(k+1)**4*v-num*u
            # Alternating series has decreasing later terms, so these two
            # successive partial sums bracket the entire value.
            if v*nxt>0:
                return (1 if v>0 else -1),k
    raise ArithmeticError('did not certify sign')

if __name__=='__main__':
    J=int(argv[1]) if len(argv)>1 else 80
    t0=perf_counter()
    for j in range(1,J+1):
        q=round((1<<20)*(j*pi+3*pi/8)/(2*sqrt(2)))
        p=1<<20
        s,k=exact_sign_L(q,p)
        assert s==(-1)**j
        print(j,q,p,s,k)
    print('Seconds:',perf_counter()-t0)
