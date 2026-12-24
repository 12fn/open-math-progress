"""The closed end b>=4.5 for formula (7) (proof.md, sections 6 and 7) and the constants in the proof of Theorem 2, in interval arithmetic. P_0(4.5): largest value of either program's table."""
from fractions import Fraction as Fr
from normcert import iv,ivf,Qiv
from files import data,num
b=ivf(Fr(9,2)); E=iv.exp(iv.mpf(1)/2-b*b/2); c=ivf(Fr(3,40)); g=ivf(Fr(7,10)); lnT=iv.ln(iv.mpf(4194304))
A=max(num(l.split()[2]) for l in data('free_table.txt') if l.split()[1]=='4490000'); B=max(max(map(num,l.split()[1:])) for l in data('freeB.txt') if l.split()[0]=='4490000')
P=ivf(Fr(4,10**4)); assert max(A,B)<0.0004
def total(z):
    """(b ln(n/T0)/4+1) e^(1/2-b^2/2) at b=4.5 with ln n<=(b-1-0.7 z)/0.075; T0=1 when z is a lower bound of the range"""
    return (b*((b-1-g*ivf(z))/c)/4+1)*E
# alpha>=0.004 and b>=4.5 force n>T0
assert Qiv(Fr(26522,10**4)).b<ivf(Fr(4,1000)).a and ((b-1-g*ivf(Fr(26522,10**4)))/c).a>lnT.b
assert (P+total(Fr(0))).b<ivf(Fr(40,10**4)).a and total(Fr(0)).b<0.0036
assert Qiv(Fr(2326,1000)).a>ivf(Fr(1,100)).b and total(Fr(2326,1000)).b<0.0020
for al,z,m in ((Fr(1,500),Fr(28781,10**4),0.0005),(Fr(1,1000),Fr(30902,10**4),0.0003)):
    assert Qiv(z).a>ivf(al).b                                          # z<=z_alpha
    v=(b*((b-1-g*ivf(z))/c-lnT)/4+1)*E; assert v.b<m and (P+v).b<ivf(al).a; print('alpha',al,'closed end at most',float((P+v).b))
# (b (b-1-0.7z)/0.3+1) e^(1/2-b^2/2) decreases for b>=4.5: d/db ln < (2b-1)/(b(b-1-0.7z)) - b < 0, and b-1-0.7z>=1.3 for z<=3.1
assert 9/(4.5*1.3)-4.5<0
# Theorem 2 at n=30000: delta, and 1.0113+0.8992 x<x for x>=ln 30000
x=iv.ln(iv.mpf(30000)); k=x*x+1; d=k*k/(2*(30000-2*k)); assert d.b<0.194 and x.a>10.3
assert iv.sqrt(2*iv.ln(2)).b<1.17742 and (1+g*ivf(Fr(85,100))*d/x).b<1.0113 and (c+g*ivf(Fr(117742,10**5))).b<0.8992 and 0.1008*10.3>1.0113+0.0268
print('P_0(4.5): A',A,'B',B); print('ALL OK')
