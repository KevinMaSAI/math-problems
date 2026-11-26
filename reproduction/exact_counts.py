#!/usr/bin/env python3
"""Exact labeled U(2,4) counts and standard-library Sturm test."""
import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd

MASKS = tuple(tuple(int(j in s) for j in range(4))
              for r in range(3) for s in combinations(range(4),r))

def orbit_rows(N):
    """Dictionary values are for ONE labeled target, not totals over an orbit."""
    row={(0,0,0,0):1}
    yield [1]
    for n in range(1,N+1):
        new={}
        for a in combinations_with_replacement(range(n+1),4):
            if sum(a)>2*n:
                continue
            c=0
            for mask in MASKS:
                b=tuple(x-y for x,y in zip(a,mask))
                if min(b)>=0:
                    c+=row.get(tuple(sorted(b)),0)
            if c:
                new[a]=c
        row=new
        yield [row[(k,)*4] for k in range(n//2+1)]

def split_row(n):
    """Independent two-pair multinomial count."""
    f=[factorial(i) for i in range(n+1)]
    ans=[]
    for k in range(n//2+1):
        d=n-2*k
        v=0
        for i in range(k+1):
            for j in range(max(0,i-d),min(k,i+d)+1):
                h=d+i+j
                exclusive=f[n]//(f[k-i]*f[k-j]*f[h])
                left=f[h]//(f[i]**2*f[h-2*i])
                right=f[h]//(f[j]**2*f[h-2*j])
                v+=exclusive*left*right
        ans.append(v)
    return ans

def primitive(p):
    while p and not p[-1]:
        p.pop()
    g=gcd(*p)
    return [x//g for x in p] if g else []

def negrem(p,q):
    """A positive multiple of the negative rational remainder."""
    p=p[:]
    while len(p)>=len(q) and p:
        shift=len(p)-len(q)
        l=q[-1]
        s=1 if l>0 else -1
        top=p[-1]*s
        p=[abs(l)*v for v in p]
        for j,w in enumerate(q):
            p[j+shift]-=top*w
        p=primitive(p)
    return [-v for v in p]

def variations(v):
    v=[x for x in v if x]
    return sum((a<0)!=(b<0) for a,b in zip(v,v[1:]))

def sturm(p):
    if len(p)<=1:
        return 0,0,0
    seq=[p, primitive([i*c for i,c in enumerate(p)][1:])]
    while (h:=negrem(seq[-2],seq[-1])):
        seq.append(h)
    minus=variations([q[-1]*(-1)**(len(q)-1) for q in seq])
    plus=variations([q[-1] for q in seq])
    gcd_degree=len(seq[-1])-1
    return minus,plus,gcd_degree

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--dp',type=int,default=16)
    p.add_argument('--sturm',type=int,default=40)
    args=p.parse_args()
    dp=list(orbit_rows(args.dp))
    assert split_row(0)==split_row(1)==[1]
    assert split_row(2)==[1,6]
    assert split_row(4)==[1,204,90]
    for n in range(max(args.dp,args.sturm)+1):
        row=split_row(n)
        if n<=args.dp:
            assert row==dp[n],(n,row,dp[n])
        if n<=args.sturm:
            lo,hi,g=sturm(row)
            print(n,len(row)-1,lo,hi,g)
            if g or lo-hi!=len(row)-1:
                print('NON-SIMPLE OR NON-REAL:',row)
                raise SystemExit(1)
    print(f'DP agreement through {args.dp}; distinct negative roots through {args.sturm}.')

if __name__=='__main__':
    main()
