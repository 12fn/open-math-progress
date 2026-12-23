# Referee's plan checker, written from the definitions in proof.md section 4 (conditions 1 to 5).
import sys,glob,os,collections
import numpy as np
from fld import *
import os.path; W=os.path.dirname(os.path.abspath(__file__))+'/../../checks/'
def dev(v,row):
    h=v-1; r=np.array(row); return np.concatenate([np.concatenate([[h],(r+j)%h]) for j in range(h)])
def loadrows():
    R=collections.defaultdict(list)
    for f in ('rows.txt',):
        for l in open(W+f):
            z=list(map(int,l.split()))
            if z and z[1:] not in R[z[0]]: R[z[0]].append(z[1:])
    return R
def isdesign(v,w):
    if len(w)!=v*(v-1): return False
    for d in (1,2,3):
        c=np.zeros((v,v),int); np.add.at(c,(w,np.roll(w,-d)),1)
        if (c!=1-np.eye(v,dtype=int)).any(): return False
    return True
REV='--no-reversal' not in sys.argv   # also use the reversed circles; proof.md does not mention that this is needed
_pat={}
def patterns(v,R):
    """set of 6-tuples: entry i<=5 if letter of W' equals i-th letter of W, else 6; over all disjoint distinct window pairs (W start in the first period, by the translation symmetry)"""
    if v in _pat: return _pat[v]
    S=set()
    for row in R[v]:
      for w in ((dev(v,row),dev(v,row)[::-1]) if REV else (dev(v,row),)):
        assert isdesign(v,w),v
        N=len(w); idx=(np.arange(N)[:,None]+np.arange(6))%N; win=w[idx]
        s=np.sort(win,1); dis=(s[:,1:]!=s[:,:-1]).all(1)
        for i in range(v):
            if not dis[i]: continue
            m=np.full(v,6); m[win[i]]=np.arange(6)
            off=(np.arange(N)-i)%N; ok=dis&(off>=6)&(off<=N-6)
            q=m[win[ok]]@(7**np.arange(6)); S.update(np.unique(q).tolist())
    _pat[v]=S; return S
def parse(txt):
    L=[l.split() for l in txt.strip().split('\n')]
    assert L[0][0]=='PLAN' and L[1][0]=='POLY' and L[2][0]=='DIRS' and L[3][0]=='JOIN'
    f,a,e,m=map(int,L[0][1:5]); p=int(L[1][1]); red=tuple(map(int,L[1][2:])); D=list(map(int,L[2][1:])); J=list(map(int,L[3][1:]))
    cuts=[];A=[]
    for l in L[4:]:
        if l[0]=='END': break
        assert l[-2]=='->'; z=list(map(int,l[1:-2])); assert len(z)==7; cuts.append((l[0],z[0],z[1:])); A.append(int(l[-1]))
    return f,a,e,p,red,D,J,cuts,A
def check(txt,R):
    f,a,e,p,red,D,J,cuts,A=parse(txt); k=a+e; bad=[]
    F=field(p,red)
    if F[0]!=f: return ['field']
    if len(D)!=k or len(set(D))!=k or min(D)<0 or max(D)>f: bad.append('directions')
    n=len(cuts)
    if sorted(A)!=list(range(n)): return bad+['A not a permutation']
    if bad: return bad
    P=join(F,D[:6],J); pos=testjoin(F,D[:6],P)
    if pos is None: return ['join']
    let=[];st=[];gc=[]
    for t,s,g in cuts:
        if t=='B':
            if not(0<=s<f*f) or len(set(g))!=6 or min(g)<0 or max(g)>=k: return ['block cut']
            st.append(s); let.append([(h,int(label(F,D[h],s%f,s//f))) for h in g])
        elif t=='G':
            if not(0<=s<k) or len(set(g))!=6 or min(g)<0 or max(g)>=f: return ['group cut']
            gc.append(s); let.append([(s,x) for x in g])
        else: return ['kind']
    if len(set(st))!=len(st) or sorted(gc)!=list(range(k)): bad.append('1')
    for x in range(3):
        for y in range(x+1):
            C=collections.Counter
            if C((let[i][x],let[A[i]][3+y]) for i in range(n))!=C((let[i][x],let[i][3+y]) for i in range(n)): bad.append('2:%d%d'%(x,y))
    if len(set(st))==len(st):
        o=sorted((i for i in range(n) if cuts[i][0]=='B'),key=lambda i:pos[cuts[i][1]]); S=list(range(n))
        for i,j in zip(o,o[1:]+o[:1]): S[i]=j
        c=0;x=0
        while True:
            x=S[A[x]];c+=1
            if x==0: break
        if c!=n: bad.append('3')
    core=collections.defaultdict(set)
    for l in let:
        for g,x in l: core[g].add(x)
    if any(len(core[g])>17 for g in range(a,k)): bad.append('4')
    need={sum(min(g,6)*7**j for j,g in enumerate(c[2])) for c in cuts if c[0]=='B'}|{sum(6*7**j for j in range(6))}
    for v in range(a,k+1):
        if v not in R or not need<=patterns(v,R): bad.append('5:%d'%v)
    if not 0<len(st)<f*f: bad.append('number of block cuts')
    check.info=(f,a,e,n,len(st),max([len(core[g]) for g in range(a,k)] or [0]))
    return bad
if __name__=='__main__':
    R=loadrows(); nb=0
    for fn in sorted(glob.glob(W+'plans/*.txt')):
        b=check(open(fn).read(),R); f,a,e=check.info[:3]; assert os.path.basename(fn)=='%d.%d.%d.txt'%(f,a,e)
        print('OK ' if not b else 'BAD',os.path.basename(fn),'cuts %d block cuts %d of %d states, largest core %d'%(*check.info[3:5],f*f,check.info[5]),b,flush=True); nb+=bool(b)
    print('bad plans:',nb)
