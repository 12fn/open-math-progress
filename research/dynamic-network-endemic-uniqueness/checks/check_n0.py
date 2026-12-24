# The constants of proof.md 13.2 with N0 = 3*10^15: interval arithmetic (mpmath.iv), step by step in the names of 13.2. It checks the arithmetic, not the inequalities of 13.2 themselves
# (these are proved there by hand; two of them, P_N(a >= a3/2) > 0.11 and a1 >= ts/18, are sampled by check_thm9.py). Asserts; refuses -O.
import sys
if not __debug__: sys.exit('run without -O')
from mpmath import iv
iv.dps=30;I=iv.mpf;e=iv.exp(1);one=I(1);lo=lambda x:x.a;hi=lambda x:x.b
def ge(x,y): assert lo(I(x))>=hi(I(y)),(x,y)
N0=I(3)*10**15;m=N0-1
P=I('0.11');ge(1/(1+e**2),P)                              # (13.2)
# Q >= k: (i) 1+k >= J/(I1+I2), J >= e^-2(1-e^(-3/e))eta(a1), I1 <= e^(1/4)a1 eta(a1), I2 <= e a1 J
J=(1-iv.exp(-3/e))/e**2;ge(I('1.3'),iv.exp(one/4));ge(1/(I('1.3')/J+e),one/18)
c2=P*(1-iv.exp(-one/36));need=I(32)/c2;ge(m,need);ge(c2*m,8);print('Q >= k: c2 =',c2,' h* <= k/2 for m >=',need)       # h* <= max(4,16)k/(c2 m)
# Q < k
c4=(1-1/e)/16;ge(I('0.5'),c4)                             # io >= c4 kk
c5=c4*(1-iv.exp(-c4));c6=c5/(2*I('1.25'));ge(I(3)/8,c6)   # h(2/kq) >= c5 b kk/(b+kk+s), H <= 2b kk/(s+b+kk), h* <= 1.25H, h* <= b
c3=c6/(4*e**2);ge(I(3)/4*c6,c3)                           # both ranges of a
c8=1/(e/((1-iv.exp(-I(3)/4))/e**2)+I(4)/3);ge(1,c8)       # 1+k >= c8/a1
print('c4 =',c4,'\nc5 =',c5,'\nc6 =',c6,'\nc3 =',c3,'\nc8 =',c8)
case={}
case['kq a1 > 1']=I(26)/(P*c3/4)                          # h >= c3 h*/4 for a >= 1/(2 kq)
c9=c8/2;case['kq a1 <= 1, k < 1 or a1 >= 1/2']=I(26)/(P*c3*(c9/2)**2)   # a1 >= c9, kq >= 1, a >= a1/2
c10=c3*c8**3/3                                            # (1+k)^3 >= c10 m h* kq^2, 1+k <= 2k
case['kq = s+k']=I(26)*8/c10;case['kq = r']=I(26)**3*8*I('1.25')**2/c10   # kq >= k;  kq >= h*/1.25
print('c10 =',c10)
for q in case: print('  %-32s m >= %.4g'%(q,float(hi(case[q]))));ge(m,case[q])
assert lo(case['kq = r'])>I('1.9e15').b;print('N0 = 3*10^15 is enough; 10^12 or 10^15 would not be with these constants');print('ALL PASS')
