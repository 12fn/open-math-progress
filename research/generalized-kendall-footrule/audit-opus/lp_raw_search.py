from lp import *
def rawratio(s,w=None):   # sup K/R (R=2*pos part), effective weights w
    n=len(s); w=w or [1]*n; E,r,c,v,m=setup(n); ne=n*(n-1)//2
    k=np.zeros(ne+n); R=list(r);C2=list(c);V=list(v)
    for i,j in combinations(range(n),2):
        if s[i]>s[j]:
            x=w[i]*w[j]; k[E[i,j]]=x; R+=[m+i,m+j];C2+=[E[i,j]]*2;V+=[x,-x]
    for i in range(n): R+=[m+i];C2+=[ne+i];V+=[-1]
    A=coo_matrix((V,(R,C2)),shape=(m+n,ne+n)); eq=np.zeros(ne+n); eq[ne:]=2
    res=linprog(-k,A_ub=A,b_ub=np.zeros(m+n),A_eq=eq[None,:],b_eq=[1],bounds=(0,None),method='highs')
    return (0,None) if res.x is None else (-res.fun,res.x)
if __name__=='__main__':
    import sys
    if sys.argv[1]=='small':
        for n in (4,5,6,7):
            b=(0,);b5=(0,);cnt=0
            for s in permutations(range(1,n+1)):
                if s[0]==1 or s[-1]==n: continue
                q=rawratio(s)[0]
                if q>1+1e-7: cnt+=1
                if q>b[0]+1e-9:b=(q,s)
                if any(p[0]>p[1]>p[2]>p[3]>p[4] for p in combinations(s,5)) and q>b5[0]+1e-9:b5=(q,s)
            print(n,b,'h>=5',b5,'ratio>1:',cnt,flush=True)
    else:
        random.seed(int(sys.argv[1]));T=time.time()+float(sys.argv[2]);G=0;wt=sys.argv[3]=='w'
        while time.time()<T:
            n=random.choice([7,8,9,10,11,12] if wt else [9,10,11,12,13,14]); s=list(range(1,n+1)); 
            if random.random()<.7: random.shuffle(s)
            else: s.reverse()
            w=[random.choice([1,1,2,3]) if wt else 1 for _ in s]; q=rawratio(s,w)[0]; st=0
            while st<120 and time.time()<T:
                t=s[:];u=w[:];z=random.random()
                if wt and z<.4: i=random.randrange(n);u[i]=max(1,int(u[i]*random.choice([.5,.8,1.3,2,3])+random.choice([0,1])))
                elif z<.7: i,j=random.sample(range(n),2);t[i],t[j]=t[j],t[i]
                else: i,j=random.sample(range(n),2);t.insert(j,t.pop(i));u.insert(j,u.pop(i))
                x=rawratio(t,u)[0]
                if x>=q-1e-10: st=0 if x>q+1e-6 else st+1; s,w,q=t,u,x
                else: st+=1
            if q>G+1e-6: G=q;print(G,s,w,flush=True)
