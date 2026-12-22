# Referee's own check: symbolic first-passage moments from edge lists (no author code used)
import sympy as sp, random
x=sp.symbols('x',positive=True)
def moments(states,edges):
    n=len(states);ix={s:i for i,s in enumerate(states)}
    M=sp.zeros(n)
    for (i,j,r) in edges:
        M[ix[i],ix[i]]+=r
        if j in ix: M[ix[i],ix[j]]-=r
    m=M.LUsolve(sp.ones(n,1)); m=m.applyfunc(sp.factor)
    u=M.LUsolve(2*m).applyfunc(sp.factor)
    return dict(zip(states,m)),dict(zip(states,u))
def nonpoly(F):
    n,d=sp.fraction(sp.cancel(F)); return sp.Poly(d,x).degree()>0
R=sp.Rational
# 1 author's graph
m,u=moments('ABUVW',[('A','B',1),('B','A',1),('A','U',x),('B','V',x),('U','P',1),('V','W',2),('W','P',2)])
F=sp.simplify((1+x)**2*(u['A']/m['A']**2-1))
assert sp.simplify(F-(1+x**2-x**2/(2*(x+2))))==0 and sp.simplify(m['A']-1-1/x)==0
v=[F.subs(x,i) for i in (1,2,3,4)];print('author F',v,v[3]-3*v[2]+3*v[1]-v[0],sp.factor(sp.diff(F,x,3)))
# 2 supplement
m,u=moments('ABUV',[('A','B',R(1,2)),('B','A',R(1,2)),('A','U',3*x/2),('B','V',x/2),('U','P',1),('V','P',R(1,2))])
F=(1+x)**2*(u['A']/m['A']**2-1);print('suppl',sp.simplify(m['A']-1-1/x),sp.simplify(F-(1+x**2+(4*x**2+2*x)/(3*x+4))))
# 3 fully reversible family
a,b,f,g,h,k,p0=sp.symbols('a b f g h k p0',positive=True)
p=f*h/(f+g+h);q=k*p;qq=k*f*h/(g+h)
def rev(a,b,f,g,h,k):
    p=f*h/(f+g+h);q=k*p;qq=k*f*h/(g+h)
    return [('A','B',a),('B','A',b),('A','U',x),('U','A',q),('U','P',p),('B','V',x),('V','B',qq),('V','W',f),('W','V',g),('W','P',h)]
m,u=moments('ABUVW',rev(a,b,f,g,h,k))
tau=1/(p*(1+k))
print('rev mean A,B',sp.simplify(m['A']-(1+x*tau)*(1+k)/x),sp.simplify(m['B']-m['A']))
u0=(1-p0)*u['A']+p0*u['B']
F=sp.factor(sp.together((1+x*tau)**2*(u0/m['A']**2-1)))
n,d=sp.fraction(F);print('den',sp.factor(d))
x0=-(1+k)*(a+b)
res=sp.factor(sp.simplify((sp.cancel(F*(x-x0))).subs(x,x0)));print('residue at x0:',res)
# neat member
ed=rev(R(1),R(1),R(2),R(1),R(2),R(1,4));print(ed)
m,u=moments('ABUVW',ed);F=sp.factor((1+x)**2*(u['A']/m['A']**2-1));print('mean',sp.factor(m['A']),'F',F,sp.apart(F))
v=[F.subs(x,i) for i in (1,2,3,4)];print(v,v[3]-3*v[2]+3*v[1]-v[0])
# 4 branch dependent reset: stationary start law
tA,tB,vA,vB,s=sp.symbols('tA tB vA vB s')
