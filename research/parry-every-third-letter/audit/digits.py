# Referee check of the digit formula. Greedy digits from the definition; language check; automaton simulation on x[3k].
import re
def seq(a,N):
    b=a-1;U=[1,a+1,a*(a+2)];U.append(a*U[2]+b*U[1]+1)
    while len(U)<N: U.append(a*U[-1]+b*U[-2]+a*U[-4])
    return U
def greedy(n,U):
    k=0
    while U[k]<=n:k+=1
    w=[]
    for j in range(k-1,-1,-1): w.append(n//U[j]);n%=U[j]
    assert n==0;return w
def isgreedy(w,U):
    s=0
    for j,d in enumerate(reversed(w)):
        s+=d*U[j]
        if s>=U[j+1]: return False
    return True
bad=0
for a in range(2,41):
    b=a-1;U=seq(a,140)
    assert [j for j in range(140) if U[j]%a]==[0,1]
    # canonical Parry system for d_beta(1)=a b 0 a : U_n=t1U_{n-1}+..+t_nU_0+1, t=(a b 0 a-1)^omega
    t=[a,b,0,a-1];V=[1]
    for n in range(1,140): V.append(sum(t[i%4]*V[n-1-i] for i in range(n))+1)
    bad+=V!=U
    E=[[a],[b,a],[b,b,2],[b,b,1,a]]
    bad+=greedy(U[2]//a,U)!=[1,1]
    for n in range(3,130):
        q,r=divmod(n-3,4);w=[1,0]+[b,b,1,b]*q+E[r]
        g=greedy(U[n]//a,U);bad+=(g!=w)or not isgreedy(w,U) or len(w)!=n
print('a=2..40, n=2..129, digits, greediness, Parry canonical: failures',bad)
U=seq(3,40);print(U[:8]);S=set(U);rx=re.compile(r'(11|10(2212)*(3|23|222|2213))\Z')
bad=0
for k in range(400000):
    s=''.join(map(str,greedy(k,U))) if k else ''
    bad+=(bool(rx.match(s))!=(3*k in S))
print('x[3k] against the regular expression, k<400000: failures',bad)
# all words of the language up to length 60 have value U_n/3
from itertools import product
bad=0
for q in range(15):
    for e in ['3','23','222','2213']:
        s='10'+'2212'*q+e;v=sum(int(c)*u for c,u in zip(reversed(s),U+seq(3,80)[40:]));bad+=3*v!=seq(3,80)[len(s)]
print('converse: failures',bad)
# symbolic: base values and induction step for all a (polynomial identities)
import sympy as sp
a=sp.symbols('a');b=a-1;U=[sp.Integer(1),a+1,a*(a+2)];U.append(a*U[2]+b*U[1]+1)
for n in range(4,7): U.append(a*U[-1]+b*U[-2]+a*U[-4])
D=[None]+[U[m+2]/a-U[m+1] for m in range(1,5)]
T=[None,a,b*U[1]+a,b*U[2]+b*U[1]+2,b*U[3]+b*U[2]+U[1]+a]
print('D1..D4:',[sp.expand(D[i]-T[i]) for i in range(1,5)])
# step, generic state (p,q,r,s)=(U_{m-2},U_{m-1},U_m,U_{m+1}) for m>=2
p,q,r,s=sp.symbols('p q r s');X=[p,q,r,s]
for _ in range(5): X.append(a*X[-1]+b*X[-2]+a*X[-4])
f=lambda i:X[i+2]   # f(i)=U_{m+i}
print('step m>=2:',sp.expand((f(6)-a*f(5))-(f(2)-a*f(1))-a*(b*f(3)+b*f(2)+f(1)+b*f(0))))
Z=U+[a*U[6]+b*U[5]+a*U[3]]
print('step m=1:',sp.expand((Z[7]-a*Z[6])-(Z[3]-a*Z[2])-a*(b*Z[4]+b*Z[3]+Z[2]+b*Z[1])))
