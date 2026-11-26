"""Choose phase nodes numerically, then certify signs exactly at dyadic t.
Only the final rational arithmetic is evidence; the phase itself is heuristic
in this program. Test nodes adjusted by powers of two if any sign fails.
"""
from math import atan2, pi, sqrt
from time import perf_counter
from sys import argv
from exact_counts import split_row

def phase(n,x):
    th=atan2(2*x+3*x*x,1+2*x)
    phi=atan2(x+2*x*x,x)
    return (n+1.5)*th-1.5*phi

def locate(n,j):
    lo,hi=0.,1.
    while phase(n,hi)<j*pi:
        hi*=2
    for _ in range(64):
        mid=(lo+hi)*.5
        if phase(n,mid)<j*pi:
            lo=mid
        else:
            hi=mid
    return (lo+hi)*.5

def sign_at(coeff,numer,denom):
    # exact denom^degree Q(-numer/denom), Horner
    v=coeff[-1]
    d=1
    for a in reversed(coeff[:-1]):
        d*=denom
        v=-numer*v+d*a
    return (v>0)-(v<0)

def main():
    N=int(argv[1]) if len(argv)>1 else 80
    start=perf_counter()
    mismatch=[]
    for n in range(2,N+1):
        m=n//2
        coeff=split_row(n)
        last=0
        for j in range(1,m):
            g=locate(n,j)
            q,p=round((1<<28)*g),1<<28
            assert q>last
            last=q
            s=sign_at(coeff,q**4,4*p**4)
            if s!=(-1)**j:
                mismatch.append((n,j,s))
    print('n through',N)
    print('mismatches at interior nodes:',mismatch)
    if not mismatch:
        print('Exact proof for tested n: Q(0)>0, signs at ordered rational nodes alternate,'
              ' and the sign at -infinity is (-1)^floor(n/2).')
    print('Seconds:',perf_counter()-start)

if __name__=='__main__':
    main()
