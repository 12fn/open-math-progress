# Field F_p[X]/(X^e + red[e-1]X^(e-1)+...+red[0]); element code = base-p digits, constant term first. Referee's own code.
import numpy as np
from functools import lru_cache
@lru_cache(None)
def field(p,red):
    e=len(red); q=p**e
    assert p>1 and all(p%i for i in range(2,int(p**.5)+1))
    dig=np.array([[(a//p**i)%p for i in range(e)] for a in range(q)],dtype=np.int64)
    w=p**np.arange(e)
    add=((dig[:,None,:]+dig[None,:,:])%p)@w
    # matrix of multiplication by X^i applied to basis
    pw=[np.eye(e,dtype=np.int64)[0]]
    for i in range(2*e-2):
        v=pw[-1]; top=v[-1]; n=np.roll(v,1); n[0]=0; n=(n-top*np.array(red))%p; pw.append(n)
    pw=np.array(pw).reshape(-1,e)
    mul=np.zeros((q,q),dtype=np.int64)
    for a in range(q):
        c=np.zeros((q,2*e-1),dtype=np.int64)
        for i in range(e): c[:,i:i+e]+=dig[a,i]*dig
        mul[a]=((c%p)@pw%p)@w
    assert ((mul[1:,1:]>0).all()) and all(len(set(mul[a]))==q for a in range(1,q)), "not a field"
    neg=np.array([int(np.where(add[a]==0)[0][0]) for a in range(q)])
    inv=np.zeros(q,dtype=np.int64)
    for a in range(1,q): inv[a]=int(np.where(mul[a]==1)[0][0])
    return q,add,mul,neg,inv
def label(F,s,x,y):
    q,add,mul,neg,inv=F
    return y if s==q else add[x,mul[s][y]]
def join(F,d,prm):
    """successor permutation P on states x+q*y from the formula in [E] section 2"""
    q,add,mul,neg,inv=F; al,be,ga,a,b,c1,c2=prm; sub=lambda u,v:add[u,neg[v]]
    sq=np.zeros(q,bool); sq[[mul[x,x] for x in range(q)]]=True
    k=np.arange(q*q); x=k%q; y=k//q
    u=mul[sub(d[2],d[1])][label(F,d[0],x,y)]; v=mul[sub(d[1],d[0])][label(F,d[2],x,y)]
    de=sub(add[al,ga],be)
    hv=add[mul[de][v],np.where(sq[v],mul[a][v],mul[b][v])]
    U=add[add[mul[al][u],mul[be][v]],c1]; V=add[add[mul[ga][u],hv],c2]
    A=mul[inv[sub(d[5],d[4])]][U]   # H_{d3}
    B=mul[inv[sub(d[4],d[3])]][V]   # H_{d5}
    yy=mul[inv[sub(d[5],d[3])]][sub(B,A)]; xx=sub(A,mul[d[3]][yy])
    return xx+q*yy
def testjoin(F,d,P):
    """returns position of every state on the cycle from 0; asserts one cycle and the six bijections"""
    q=F[0]; k=np.arange(q*q); x=k%q;y=k//q
    if len(set(d))!=6 or max(d)>=q: return None
    if len(np.unique(P))!=q*q: return None
    H=[label(F,s,x,y) for s in d]
    for a in range(3):
        for b in range(a+1):
            if len(np.unique(H[a]*q+H[3+b][P]))!=q*q: return None
    pos=np.full(q*q,-1); s=0; Pl=P.tolist()
    for i in range(q*q):
        if pos[s]>=0: return None
        pos[s]=i; s=Pl[s]
    return pos if s==0 else None
