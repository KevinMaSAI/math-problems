"""Independent audit of the singleton/axial-pair count."""
from math import factorial
from itertools import product
from exact_counts import split_row

U=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))

def count_by_singleton_profile(n):
    f=[factorial(i) for i in range(n+1)]
    row=[0]*(n//2+1)
    for h in product(range(n+1),repeat=4):
        s=sum(h)
        if s>n or s%2:
            continue
        delta=[-sum(h[i]*U[i][j] for i in range(4))//2 for j in range(3)]
        d=list(map(abs,delta))
        k0,remainder=divmod(s+2*sum(d),4)
        assert remainder==0
        q=n-s-sum(d)
        if q<0:
            continue
        singlefac=f[h[0]]*f[h[1]]*f[h[2]]*f[h[3]]
        for l in range(q//2+1):
            for l0 in range(l+1):
                for l1 in range(l-l0+1):
                    ell=(l0,l1,l-l0-l1)
                    prod=f[q-2*l]*singlefac
                    for i in range(3):
                        prod*=f[ell[i]]*f[ell[i]+d[i]]
                    v,rest=divmod(f[n],prod)
                    assert rest==0
                    row[k0+l]+=v
    return row

if __name__=='__main__':
    sums=[tuple(U[i][k]+U[j][k] for k in range(3))
          for i in range(4) for j in range(i)]
    assert set(sums)=={tuple(s*int(i==j) for i in range(3))
                       for j in range(3) for s in (-2,2)}
    for n in range(13):
        assert count_by_singleton_profile(n)==split_row(n)
    print('Independent profile counts and opposing-pair coordinate mapping verified through n=12.')
