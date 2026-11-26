"""Faster exact coefficient generation. Uses only positive integer products.
Separate even and odd inclusion-exclusion sums before subtracting.
"""
from time import perf_counter
from sys import argv
from exact_counts import split_row

def conv(a,b):
    if not a or not b:
        return []
    if not min(max(a),max(b)):
        return [0]*(len(a)+len(b)-1)
    bits=max(a).bit_length()+max(b).bit_length()+min(len(a),len(b)).bit_length()
    w=(bits+7)//8
    aa=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in a),'little')
    bb=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in b),'little')
    out=(aa*bb).to_bytes(w*(len(a)+len(b)-1),'little')
    return [int.from_bytes(out[i:i+w],'little') for i in range(0,len(out),w)]

def facts(N):
    f=[1]*(N+1)
    for j in range(1,N+1):
        f[j]=f[j-1]*j
    return f

def exact_div(a,b):
    q,r=divmod(a,b)
    assert r==0
    return q

def matchings(k,f):
    b=[exact_div(f[k],f[k-2*j]*f[j]*(1<<j)) for j in range(k//2+1)]
    b=conv(b,b)
    b=conv(b,b)
    e=[0]*len(b)
    o=[0]*len(b)
    for l,x in enumerate(b):
        (e if l%2==0 else o)[l]=x*(f[4*k-2*l]<<l)
    c=[f[2*k]//f[r] for r in range(2*k+1)]
    even,odd=conv(e,c),conv(o,c)
    ans=[exact_div(even[j]-odd[j],(f[4*k-2*j]*f[2*k])<<j) for j in range(2*k+1)]
    assert min(ans)>0
    return ans

def rows(N):
    f=facts(2*N)
    ans=[[0]*(n//2+1) for n in range(N+1)]
    for k in range(N//2+1):
        m=matchings(k,f)
        d=N-2*k
        c=[f[d]//f[j] for j in range(d+1)]
        result=conv(m[::-1][:d+1],c)
        denom=f[d]*f[k]**4
        for j in range(d+1):
            ans[2*k+j][k]=exact_div(result[j]*f[2*k+j],denom)
    return ans

if __name__=='__main__':
    n=int(argv[1]) if len(argv)>1 else 100
    t=perf_counter()
    results=rows(n)
    t1=perf_counter()
    for i,a in enumerate(results[:min(n+1,41)]):
        assert a==split_row(i),i
    for i in set(range(20,n+1,max(1,n//10))) | {n}:
        assert results[i]==split_row(i),i
    print('Exact faster coefficient generation through',n,'in',round(t1-t,3),'seconds.')
    print('Cross-checks versus direct formula passed. No root claim from this script.')
