from fractions import Fraction as F
from audit_bulk_constants import rt,h,em,f,PIL,PIU
rt2=rt(2)[1]
def W(T):
    T=F(T)
    return (h(rt2,3)*f(T*F(4,25))
            +2*h(3*rt2/2,3)*f(T*F(8,75))
            +2*h(2*rt2,3)*f(T/8)
            +2*h(3*rt2,3)*f(T*F(3,16))
            +h(PIU*rt2*T,3)*em(T*F(2,5)))
def G(J):
    return h(rt2,3)*(J*F(15,4)*h(F(5,4),7)+F(1,2)*h(F(5,4),9))
assert G(F(7,4))<27 and G(F(11,10))<18
assert h(F(101,100),3)*(F(9,8)*F(15,4)*h(F(5,4),7)+F(1,256)*h(F(5,4),9))<10
assert rt2/3+F(7,4)**2*F(2,3)/(2*(1-F(14,75)))<F(7,4)
assert rt2/3+F(7,4)**2*F(9,25)/(2*(1-F(7,4)*F(9,25)*F(4,25)))<F(11,10)
assert F(5,9)+F(9,8)**2*F(3,4)/(2*(1-F(9,8)*F(3,4)*F(4,25)))<F(9,8)
p=F(18,40)+W(40)+9*em(15)
q=F(27,60)+W(60)+9*em(F(60,16))
r=F(11,10)*(F(10,172)+W(172))+F(1,10)
assert (p<F(19,20) and q<F(4,5) and r<F(1,5))
for label,value in [('compact low x',p),('compact moderate x',q),('right',r)]:
    print(label, 'milli-upper-bound', (value.numerator*1000+value.denominator-1)//value.denominator)
