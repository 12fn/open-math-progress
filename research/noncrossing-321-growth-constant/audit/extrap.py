import pickle
from mpmath import mp,mpf,matrix,lu_solve,polyroots
mp.dps=120
a=[mpf(x) for x in pickle.load(open('a.pkl','rb'))]; N=len(a)-1
def eps(s):
    # Wynn epsilon, last even-column entries
    e0=[mpf(0)]*(len(s)+1); e1=list(s); out=[]
    k=0
    while len(e1)>1:
        e2=[e0[i+1]+1/(e1[i+1]-e1[i]) for i in range(len(e1)-1)]
        e0,e1=e1,e2; k+=1
        if k%2==0: out.append(e1[-1])
    return out
for M in (N//2,3*N//4,N):
    r=[a[n+1]/a[n] for n in range(M-41,M)]
    e=eps(r); 
    print('N',M,'raw ratio',mp.nstr(r[-1],20)); print('  mu eps cols',[mp.nstr(x,36) for x in e[2:16:3]])
    mu=e[9]
    c=[a[n]/mu**n for n in range(M-41,M)]
    ec=eps(c); print('  c eps cols',[mp.nstr(x,28) for x in ec[2:16:3]])
