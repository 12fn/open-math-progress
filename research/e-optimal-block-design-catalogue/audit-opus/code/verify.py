"""Audit verifier, written from scratch (no import from the author's package).
Reads the freshly downloaded XML in ../src and the certificates in ../../cert, ../../scout/cert."""
import bz2,re,json,glob,os,sys
from itertools import combinations
from math import gcd
import numpy as np, sympy as sp
H=os.path.dirname(os.path.abspath(__file__)); SRC=H+'/../src/'; P=H+'/../../'
def xml(f): return bz2.open(SRC+f,'rt',encoding='latin1').read()
def designs(t):
    out={}
    for body in re.findall(r'<block_design\b(.*?)</block_design>',t,re.S):
        i=re.search(r'\bid="([^"]+)"',body)[1]
        bl=re.search(r'<blocks\b[^>]*>(.*?)</blocks>',body,re.S)[1]
        B=[tuple(map(int,re.findall(r'<z>(\d+)</z>',x))) for x in re.findall(r'<block>(.*?)</block>',bl,re.S)]
        assert i not in out; out[i]=(B,re.findall(r'<note>(.*?)</note>',body,re.S))
    return out
def graphs(v,q,f):
    G={}
    for i,(B,notes) in designs(xml(f)).items():
        g=int(i.split('-g')[1]); m=0; best=False
        for n in notes:
            x=re.search(r'(\d+)-complement',n)
            if x: m=max(m,int(x[1]))
            if 'is an E-optimal discrepancy' in n: best=True
        A=np.zeros((v,v),int)
        for a,b in B: A[a,b]+=1; A[b,a]+=1
        if m: A=m*(1-np.eye(v,dtype=int))-A
        assert (A.sum(1)==q).all(),(i,A.sum(1),m)
        G[g]=(A,best,notes)
    return G
FILES={(10,6):'v10-q6-x0',(12,2):'v12-q2-x0',(13,4):'v13-q4-x4',(14,3):'v14-q3-x1',(14,5):'v14-q5-x7'}
G={k:graphs(*k,f+'.ga.txt.bz2') for k,f in FILES.items()}
def evalue(D,q):  # largest eigenvalue on contrasts
    v=len(D); w=np.linalg.eigvalsh(D-q/v*np.ones((v,v))-100*np.ones((v,v))/v); return w[-1]
def check(B,v,q,k,b,D,simple=True):
    r,z=divmod(b*k,v); assert z==0
    lam,qq=divmod(r*(k-1),v-1); assert qq==q
    assert len(B)==b
    N=np.zeros((v,b),int)
    for j,S in enumerate(B):
        assert len(S)==k==len(set(S)); 
        for i in S: assert 0<=i<v; N[i,j]+=1
    assert N.max()==1
    if simple: assert len({tuple(sorted(S)) for S in B})==b
    M=N@N.T; assert (np.diag(M)==r).all()
    X=M-lam*(1-np.eye(v,dtype=int))-r*np.eye(v,dtype=int); assert (X==D).all()
    kC=k*np.diag(N.sum(1))-M
    w=np.linalg.eigvalsh(kC+10**4*np.ones((v,v))) # move constant vector away
    return w[0]/k, r, lam
if __name__=='__main__':
    for (v,q),g in G.items():
        ev=[round(evalue(A,q),9) for A,_,_ in g.values()]
        print(v,q,'n=',len(g),'flagged best',sum(b for _,b,_ in g.values()),'evalues',sorted(set(ev))[:4],'entries',{(int(A[~np.eye(v,dtype=bool)].min()),int(A.max())) for A,_,_ in g.values()})
    print([ (g,[n for n in G[14,5][1][2]]) for g in [1]], G[14,3][1][2])
    note=xml('v10-q6-k5-b30-ext1.ig.txt.bz2')
    un={int(x) for x in re.search(r'unsettled are #([\d,]+)',note)[1].split(',')}
    old={int(i.split('-g')[1]):B for i,(B,_) in designs(note).items()}
    ex={38,39,40,41,42,43,44,52,63}
    print('unsettled',sorted(un),len(un),'old',len(old),'partition ok',set(old)|un|ex==set(range(1,90)) and len(old)+len(un)+9==89)
    reps=0
    for g,B in old.items(): 
        check(B,10,6,5,30,G[10,6][g][0],False); reps+=len({tuple(sorted(s)) for s in B})<30
    print('archive 67 designs realise graph IDs; nonsimple:',reps)
    d12={int(i.split('-g')[1]):B for i,(B,_) in designs(xml('v10-q6-k5-b12-ext1.igm.txt.bz2')).items()}
    s12=[len({tuple(sorted(s)) for s in B})==12 for g,B in d12.items() if check(B,10,6,5,12,G[10,6][g][0],False)]
    print('12-block archive',sorted(d12),'simple',sum(s12))
    seen={}
    for f in sorted(glob.glob(P+'cert/*.json')):
        n=os.path.basename(f)[:-5]; B=json.load(open(f))
        if n.startswith('bibd'):
            _,v,k=n.split('-'); v,k=int(v),int(k); b=len(B); 
            mu,r,lam=check(B,v,0,k,b,np.zeros((v,v),int)); 
            per=min(h for h in range(1,1000) if h*k%v==0 and (h*k//v*(k-1))%(v-1)==0)
            print(n,'b',b,'r',r,'lam',lam,'min admissible b',per); assert per==b; continue
        v,q,k,b,g=map(int,re.fullmatch(r'(\d+)-(\d+)-(\d+)-(\d+)-g(\d+)',n).groups())
        mu,r,lam=check(B,v,q,k,b,G[v,q][g][0]); e=3**.5 if v==12 else 1
        assert abs(mu-(v*lam+q-e)/k)<1e-9,(n,mu)
        bound=v/(v-1)*(r*(k-1)-2)/k; assert mu>bound+1e-3
        assert G[v,q][g][1]
        seen.setdefault((v,q,k,b),[]).append(g)
        if v>10: 
            D=G[v,q][g][0]; c={}
            for i,j in combinations(range(v),2): c[int(lam+D[i,j])]=c.get(int(lam+D[i,j]),0)+1
            print(n,'r',r,'lam',lam,dict(sorted(c.items())),'mu %.6f bound %.6f'%(mu,bound))
    for k_,x in seen.items(): print(k_,len(x),sorted(x) if len(x)<20 else 'missing '+str(sorted(set(range(1,90))-set(x))))
    ns=0
    for f in glob.glob(P+'scout/cert/*.json'):
        t=json.load(open(f)); k_=(t['v'],t['q'])
        if k_ in G: check(t['blocks'],t['v'],t['q'],t['k'],t['b'],G[k_][t['graph']][0]); ns+=1
    print('scout ok',ns)
    # five-subset obstruction etc
    def deficit(D,v,k,b,s):
        r=b*k//v; lam=r*(k-1)//(v-1); a,rem=divmod(r*s,b)
        need=(b-rem)*(a*(a-1)//2)+rem*(a*(a+1)//2)
        best=min(((sum(lam+int(D[i,j]) for i,j in combinations(S,2)),S) for S in combinations(range(v),s)))
        return best[0]-need,best[1],best[0],need
    for b in (12,30,48,66,84):
        bad={}
        for g,(D,_,_) in G[10,6].items():
            m=min(deficit(D,10,5,b,s) for s in range(2,6))
            if m[0]<0: bad[g]=m
        print('b',b,'excluded by counting',len(bad),sorted(bad) if b>12 else 'survive '+str(sorted(set(G[10,6])-set(bad))))
        if b==30: print({g:(m[2],m[3],m[1]) for g,m in bad.items()})
    for v,q,k,b0 in [(12,2,5,120),(13,4,5,65),(14,3,5,84),(14,3,6,56),(14,3,7,40),(14,5,6,63),(14,5,7,58)]:
        adm=[b for b in range(1,b0+600) if b*k%v==0 and (b*k//v)*(k-1)%(v-1)==q]
        print(v,q,k,'admissible b',adm[:6])
        for b in adm:
            if b<b0:
                print('  small',b,[ (s,)+deficit(G[v,q][1][0],v,k,b,s) for s in range(2,8) if deficit(G[v,q][1][0],v,k,b,s)[0]<0])
    print('10,6,5 admissible',[b for b in range(1,130) if b*5%10==0 and (b*5//10)*4%9==6])
