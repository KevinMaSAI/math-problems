"""Certify only the first 30 sample signs for the finite 3000..5999 window.
All higher signs are supplied by the proven bulk lemma for n>=3000.
"""
from fractions import Fraction
from math import factorial
from time import perf_counter
from sys import argv
from fast_coefficients import matchings, facts, exact_div

K=100
BETA=Fraction(707,1000)
SCALE=10**16

def table():
    f=facts(4*K)
    tab=[]
    for k in range(K+1):
        row=[0]*(4*k+1)
        for e,b in enumerate(matchings(k,f)):
            d=4*k-e
            row[d]=exact_div(b*f[d],f[k]**4)
        tab.append(row)
    return tab

def horner(a,num,den):
    n=a[-1]
    d=1
    for b in reversed(a[:-1]):
        d*=den
        n=den*0-num*n+d*b
    return n,d

def run(lo,hi):
    assert 3000<=lo<=hi
    t=perf_counter()
    assert 2*34**(4*(K+1))*SCALE < factorial(K+1)**4
    assert 2*34**4 < (K+2)**4
    R=[Fraction(111*j+42,100) for j in range(1,31)]
    assert R[-1]+BETA*R[-1]**2/lo < 34
    assert Fraction(20,7)*(R[-1]+BETA*R[-1]**2/lo) < 31*Fraction(314,100)
    st=table()
    checked=0
    for n in range(hi+1):
        if n>=lo:
            a=[x[0] for x in st]
            for j,r in enumerate(R,1):
                q=(r+BETA*r*r/n)/n
                v,d=horner(a,q.numerator**4,q.denominator**4)
                assert (-1)**j*v*SCALE>d,(n,j)
            checked+=1
            if checked%500==0: print('verified through n =',n,flush=True)
        if n<hi:
            for c in st:
                for j in range(len(c)-1):
                    c[j]+=c[j+1]
    print(f'All 30 endpoint signs verified for every n from {lo} through {hi}.')
    print(f'Total seconds: {perf_counter()-t:.3f}')
if __name__=='__main__':
    run(int(argv[1]) if len(argv)>1 else 3000,int(argv[2]) if len(argv)>2 else 5999)
