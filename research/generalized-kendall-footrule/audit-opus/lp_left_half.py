from lp import *
def fk(s,mode):
    n=len(s);E,r,c,v,m=setup(n);ne=n*(n-1)//2;A=coo_matrix((v,(r,c)),shape=(m,ne)); a=tvec(s,E,ne)
    f={'slot':a,'box':(a+tvec(s,E,ne,True))/2,'fix':(a+tvec(inv(s),E,ne))/2}[mode]
    res=linprog(-f,A_ub=A,b_ub=np.zeros(m),A_eq=kvec(s,E,ne)[None,:],b_eq=[1],bounds=(0,None),method='highs')
    return (np.inf,None) if res.x is None else (-res.fun,res.x)
for mode in('slot','box','fix'):
  for n in (3,4,5,6,7):
    b=(0,);g=0
    for s in permutations(range(1,n+1)):
        if s==tuple(range(1,n+1)):continue
        q,x=fk(s,mode); g+= q>3+1e-7
        if q>b[0]+1e-9:b=(q,s,x)
    print(mode,n,b[0],b[1],b[2],'count>3',g,flush=True)
