"""Finite bridge: certify 38 exact signs for each n=385,...,5999 by truncation.
Bulk signs j>=39 are covered by compact_39_proof.md.
"""
from fractions import Fraction as F
from math import factorial
from time import perf_counter
from sys import argv
from fast_coefficients import matchings, facts, exact_div
from phase_sign_experiment import locate

K,SCALE=150,10**16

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
        n=-num*n+d*b
    return n,d

def run(lo,hi):
    assert 385<=lo<=hi
    t=perf_counter()
    assert 2*50**(4*(K+1))*SCALE < factorial(K+1)**4
    assert 2*50**4 < (K+2)**4
    st=table()
    checked=0
    P=1<<24
    for n in range(hi+1):
        if n>=lo:
            a=[x[0] for x in st]
            last=0
            for j in range(1,39):
                q=round(P*locate(n,j))
                assert q>last
                last=q
                # |t|=x^4/4, and n x/sqrt(2) < 50
                assert 5*n*q < 350*P
                v,d=horner(a,q**4,4*P**4)
                assert (-1)**j*v*SCALE>d,(n,j)
            x=F(last,P)
            z=(2*x+3*x*x)/(1+2*x)
            assert 0<z<1
            # arctan(z) <= z-z^3/3+z^5/5. Arg(B)>=pi/4.
            assert (n+F(3,2))*(z-z**3/3+z**5/5)<(39+F(3,8))*F(314,100),n
            checked+=1
            if checked%500==0: print('verified through n =',n,flush=True)
        if n<hi:
            for c in st:
                for j in range(len(c)-1):
                    c[j]+=c[j+1]
    print(f'38 endpoint signs and the transition order certified for every n from {lo} through {hi}.')
    print(f'Total seconds: {perf_counter()-t:.3f}')
if __name__=='__main__':
    run(int(argv[1]) if len(argv)>1 else 385,int(argv[2]) if len(argv)>2 else 5999)
