from mpmath import *
mp.dps=30
def I0(u): return exp(u*u/2)*sqrt(pi/2)*erfc(u/sqrt(2))
def p(u): return 1/I0(u)-u
f=lambda u: log(p(u)*(p(u)+u))+p(u)**2/2
prev=None
sg=[(u/mpf(4),f(u/mpf(4))) for u in range(-40,80)]
print('sign changes',[a[0] for a,b in zip(sg,sg[1:]) if a[1]*b[1]<0])
u=findroot(f,(-2.5,-1.5),solver='anderson'); print('u*',u,'kappa',p(u))
for N,r in [(5,'.060269912831394'),(20,'.49832322880632'),(100,'.77091598888087'),(300,'.86705443277538')]: print(N,(1-mpf(r))*sqrt(N))
