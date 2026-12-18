"""Rational arithmetic audit of local-error and tail constants."""
from fractions import Fraction as F
from math import isqrt
from left_effective_margins import exp_bounds

PIL, PIU = F(314,100), F(22,7)
D=10**12
def rt(q):
    q=F(q)
    a=isqrt(q.numerator*D*D//q.denominator)
    return F(a,D),F(a+1,D)

def h(q,k):
    """Upper bound on q^(k/2), k a positive integer."""
    return rt(q**k)[1]

def em(q):
    return 1/exp_bounds(F(q))[0]

def f(q):
    """Upper bound on normalized three-dimensional Gaussian tail;
    here q is the squared radius."""
    lo,hi=rt(q)
    return 2/rt(PIL)[0]*(hi+1/(2*lo))*em(q)

if __name__=="__main__":
    rt2=rt(2)[1]
    h2=h(rt2,3)
    local1=h2*(3*F(15,4)*h(F(4,3),7)+F(18,8)*h(F(4,3),9))
    local2=h2*(F(5,6)*F(15,4)*h(F(5,4),7)+F(50,72)*h(F(5,4),9))
    local0=h2*(3*F(15,4)*h(F(2),7)+F(18,25)*F(105,8)*h(F(2),9))
    assert (local0<600 and local1<70 and local2<16)
    right=F(11,10)*(F(600,1350)+5*em(F(1350,32)))+100*em(F(3000,320))+F(1,10)
    assert right<F(3,5)
    T=F(120)
    mid=[70/T,h2*f(T/16),2*h(3*rt2/2,3)*f(T/24),h(3*rt2,3)*em(T/16),
         h(PIU*rt2*T,3)*em(T/6)]
    assert sum(mid)<F(3,4)
    T=F(40)
    small=[16/T,h2*f(F(4,25)*T),2*h(3*rt2/2,3)*f(F(8,75)*T),
           2*h(2*rt2,3)*f(T/8),2*h(3*rt2,3)*f(F(3,16)*T),
           h(PIU*rt2*T,3)*em(F(2,5)*T),9*em(T/2)]
    assert sum(small)<F(9,10)
    assert 2*h(F(75,14)/PIL,3)<5
    n=5_000_000
    e=F(20*34**2,n)
    assert exp_bounds(e)[1]<2 and 10*e<F(1,20)
    for name, value in [('local0',local0),('local1',local1),('local2',local2),
                        ('right',right),('mid',sum(mid)),('small',sum(small))]:
        print(name, 'milli-upper-bound', (value.numerator*1000+value.denominator-1)//value.denominator)
