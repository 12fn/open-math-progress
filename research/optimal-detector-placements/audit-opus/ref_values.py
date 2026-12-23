"""Referee program 1 (shares no code with the author's).  N*(1-Pe) = E_0[max(1, max_i L_i)], where under the 'empty site' law
the alarm counts are independent Bin(v_i,f) and L_i(a)=(d/f)^a((1-d)/(1-f))^(v_i-a); evaluated through the distribution function.
Checked against the literal definition (min over rules of the error, all N sites) for small cases and M=9."""
import json,os,sys,itertools
from fractions import Fraction as F
from math import comb
A=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','checks','certificates','')
def parts(n,m=None):
    m=m or n
    if n==0: yield(); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def V(v,f,d,N):
    if f==0: return literal(v,f,d,N)
    law={k:[((d/f)**a*((1-d)/(1-f))**(k-a),comb(k,a)*f**a*(1-f)**(k-a)) for a in range(k+1)] for k in set(v)}
    base=[F(1)] if N>len(v) else []
    vals=sorted({x for l in law.values() for x,_ in l}|set(base)); tot=F(0); prev=F(0)
    for x in vals:
        c=F(1) if (not base or x>=1) else F(0)
        for k in law: c*=sum((p for y,p in law[k] if y<=x),F(0))**v.count(k)
        tot+=x*(c-prev); prev=c
    assert prev==1; return tot
def literal(v,f,d,N):
    M=sum(v); u=[i for i,k in enumerate(v) for _ in range(k)]; tot=F(0)
    for y in itertools.product((0,1),repeat=M):
        p=[]
        for i in range(N):
            q=F(1)
            for s,o in zip(u,y): z=d if s==i else f; q*=z if o else 1-z
            p.append(q)
        tot+=min(sum(p)-x for x in p)          # error mass * N, literal
    return N-tot
def maj(a,b):
    n=sum(a); return all(sum(a[:i])>=sum(b[:i]) for i in range(1,n+1))
def opt(M,f,d,N):
    t=sorted(((V(v,f,d,N),v) for v in parts(M)),reverse=True); return [v for x,v in t if x==t[0][0]],(t[0][0]-t[1][0] if M>1 else 0),t[1][1] if M>1 else None
if __name__=="__main__":
    for M in range(1,6):
        for v in parts(M):
            for f,d in ((F(1,3),F(3,4)),(F(2,5),F(3,7)),(F(1,5),F(1)),(F(0),F(1,2)),(F(0),F(1))):
                for N in (M,M+1,M+3): assert V(v,f,d,N)==literal(v,f,d,N)
    print("formula = literal definition, M<=5, N=M,M+1,M+3, incl f=0,d=1")
    f,d=F(5,24),F(1,3); a=[V((3,2,1,1,1,1),f,d,9)-V(w,f,d,9) for w in ((3,1,1,1,1,1,1),(2,2,2,1,1,1))]
    print("source (7,8):")
    for f,d in (("0.46","0.6"),("0.48","0.6"),("0.48","0.5")):
        for N in (8,7): o=opt(7,F(f),F(d),N); print("  ",f,d,"N",N,o[0],"lead",float(o[1]),"next",o[2])
    C={}
    for r in json.load(open(A+'failures.json'))['points']:
        M=r['M']; b=[]
        for q in r['points']:
            f,d=F(q['PF']),F(q['PD'])
            for N in (M,M+1):
                o,l,_=opt(M,f,d,N); assert o==[tuple(q['best'])]
                if M==9: print("  M=9",f,d,"N",N,o,l)
            b.append(o[0])
        assert not maj(*b) and not maj(b[1],b[0]); print("failure M",M,b,"ok, N=M and N>M")
    for r in json.load(open(A+'forced.json')):
        M=r['M']; f,d=F(r['PF']),F(r['PD']); b=tuple(r['best']); assert 0<=f<d<=1
        assert opt(M,f,d,M+1)[0]==[b]; C.setdefault(M,[]).append(b)
        if b!=(1,)*M: assert opt(M,f,d,M)[0]==[b]
    for M,c in C.items(): print("forced M",M,len(c),c, "chain" if all(maj(c[i],c[i+1]) for i in range(len(c)-1)) else "NOT CHAIN")
    for r in json.load(open(A+'fixed_lines.json')):
        M=r['M']; b=[]
        for q in r['points']:
            f,d=F(q['PF']),F(q['PD'])
            for N in (M,M+1): o,l,_=opt(M,f,d,N); assert o==[tuple(q['best'])]
            b.append(o[0]); print("  8.1",M,f,d,o,float(l))
        assert r['points'][0][r['fixed']]==r['points'][1][r['fixed']] and not maj(*b) and not maj(b[1],b[0])
    if len(sys.argv)>1:
        for N in (9,10):
            for f,d,v in ((F(5,24),F(1,3),(3,2,1,1,1,1)),(F(1,3),F(23,24),(2,2,2,2,1))): assert V(v,f,d,N)==literal(v,f,d,N)
        print("M=9 values = literal")
    print("ALL OK")
