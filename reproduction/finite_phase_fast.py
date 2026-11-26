"""Finite coverage using fast coefficient preparation and exact sign tests."""
from sys import argv
from time import perf_counter
from fast_coefficients import rows
from phase_sign_experiment import locate, sign_at

def run(N):
    now=perf_counter()
    Q=rows(N)
    print('Generation seconds:',perf_counter()-now,flush=True)
    for n,a in enumerate(Q):
        m=n//2
        assert a[0]==1 and a[-1]>0
        p,prev=1<<28,0
        for j in range(1,m):
            q=round(p*locate(n,j))
            assert q>prev
            assert sign_at(a,q**4,4*p**4)==(-1)**j,(n,j)
            prev=q
    print(f'All 0 <= n <= {N} certified by signs at increasing rational samples.')
    print('Total seconds:',perf_counter()-now)
if __name__=='__main__':
    run(int(argv[1]) if len(argv)>1 else 360)
