# counter with carry on three factors: one cycle, all six maps (2) bijective, and the slow-state-zero claim (3)
from planref import *   # reads the companion page's file, because joins.txt has no factors below 17
Z={}
for l in open(W+'../../circular-designs-every-distance/checks/params.txt'):
    z=list(map(int,l.split())); p,e=z[:2]; F=field(p,tuple(z[2:2+e])); d=z[2+e:8+e]; Z[F[0]]=(F,d,join(F,d,z[8+e:]))
for fac in ((7,11,7),(11,7),(7,7,7),(17,19)):
    t=int(np.prod(fac)); 
    # state = mixed-radix code of the factor states, factor 0 lowest
    m=[q*q for q in fac]; n=t*t; s=np.arange(n); st=[]; r=s
    for M in m: st.append(r%M); r=r//M
    adv=np.ones(n,bool); nx=[]
    for q,x in zip(fac,st):
        P=Z[q][2]; y=np.where(adv,P[x],x); nx.append(y); adv=adv&(y==0)
    lab=lambda S,g:sum(label(Z[q][0],Z[q][1][g],x%q,x//q)*int(np.prod(fac[:i])) for i,(q,x) in enumerate(zip(fac,S)))
    for a in range(3):
        for b in range(a+1): assert len(np.unique(lab(st,a)*t+lab(nx,3+b)))==n
    P=sum(y*int(np.prod(m[:i])) for i,y in enumerate(nx)).tolist(); x=0; seq=[]
    for _ in range(n): seq.append(x); x=P[x]
    assert x==0 and len(set(seq))==n
    zero=[x for x in seq if x<m[0]]; o=[];y=0
    for _ in range(m[0]): o.append(y); y=int(Z[fac[0]][2][y])
    assert zero==o and seq[:m[0]]==o; print(fac,'ok')
