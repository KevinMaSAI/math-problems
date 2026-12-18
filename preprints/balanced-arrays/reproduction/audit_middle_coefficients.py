"""Spot-check middle coefficients independently by the two-pair row split."""
from math import comb, factorial
from finite_first38 import table
def split(n,k):
    d=n-2*k
    fac=[factorial(i) for i in range(n+1)]
    val=0
    for i in range(k+1):
        for j in range(max(0,i-d),min(k,i+d)+1):
            h=d+i+j
            val += (fac[n] * fac[h])//(fac[k-i]*fac[k-j]*fac[i]**2*fac[j]**2*fac[h-2*i]*fac[h-2*j])
    return val
if __name__=='__main__':
    T=table()
    for n,k in [(385,71),(599,95),(1000,68),(1451,84),(2999,102),(3000,96),(5999,32)]:
        m=sum(v*comb(n,d) for d,v in enumerate(T[k]) if d<=n)
        assert m==split(n,k),(n,k)
        print(n,k,'exact match',flush=True)
