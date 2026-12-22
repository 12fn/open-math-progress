# Conventions at small cutoffs; paper constants; endpoint signs for every l; H-type inequalities; conjecture stress test.
from flint import arb, ctx
from fractions import Fraction as Fr
from math import comb, factorial
from ref import D, root
ctx.prec=400
def F(r,x):   # paper section 5 formula
    x=arb(x); p=(-x).exp(); s=arb(0)
    for k in range(1,400):
        p=p*x/k
        if r==0: s+= p if k==1 else 2*p/k
        elif k>r: s+=2*r*(k-r)*p/(k*(k-1))
    return s
def S(r,x):  # P_R(r)-P_A(r), unnormalised, with the PAPER's P_A(1)=sum p_k/k
    x=arb(x); p=(-x).exp(); s=arb(0)
    for k in range(1,400):
        p=p*x/k
        if k>=r: s+=p*( (Fr_(2*r*(k-r),k*(k-1)) if k>1 else 0) - Fr_(r,k))
    return s
def Fr_(a,b): return arb(a)/b
def am(x,lo): return max(range(lo,60),key=lambda r:float(F(r,x)))
ex={'argmax r>=0 (paper sec 5)':[], 'argmax r>=1':[], 'P_A/P_R remark after Prop 5':[]}
for m in range(2,81):
    fl=(m-2)//2
    a=am(m,0); b=am(m,1); c=max([0]+[r for r in range(1,60) if S(r,m)>0])
    for k,v in zip(ex,(a,b,c)):
        if v!=fl: ex[k].append((m,v))
for k,v in ex.items(): print(k,len(v),v)
# lambda_0
lo,hi=arb(1),arb(4)
for _ in range(200):
    mid=((lo+hi)/2).mid()
    if S(1,mid)>0: hi=mid
    else: lo=mid
print('lambda_0 =',lo.str(12,radius=False),'(paper 2.2197719)')
lo,hi=1.5,2.5
g=lambda x:float(F(0,x))
import math
for _ in range(100):
    a=lo+(hi-lo)/3;b=hi-(hi-lo)/3
    if F(0,a)<F(0,b): lo=a
    else: hi=b
print('argmax F_0 =',lo,'value',g(lo),'(paper 2.01771, 0.72647)')
print('at 4: F0,F1,F2 =',[g_.str(8,radius=False) for g_ in (F(0,4),F(1,4),F(2,4))])
print('at 3: F0,F1,F2 =',[g_.str(8,radius=False) for g_ in (F(0,3),F(1,3),F(2,3))])
print('at 7: F2,F3 =',F(2,7).str(8,radius=False),F(3,7).str(8,radius=False))
# endpoint signs every l
for l in range(2,1001):
    u=2*l if l<=7 else 2*l+1
    assert D(l,arb(u))<0 and D(l,arb(u+1))>0,l
print('endpoint signs hold for every l = 2..1000')
# H_l > 4l^2 and one-term bound start; T*
H=lambda l:Fr((2*l)**l*factorial(l),factorial(2*l))
print('first l with H>4l^2 from there on:',max(l for l in range(2,200) if H(l)<=4*l*l)+1,' H>10l^3:',max(l for l in range(2,300) if H(l)<=10*l**3)+1)
