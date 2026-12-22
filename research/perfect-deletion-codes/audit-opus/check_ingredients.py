"""Referee: rebuild every section 5-8 ingredient from proof.md text (NOT from cert/) and test it."""
import re,os
from itertools import combinations,permutations,product
from collections import Counter
from verify_codes import desc,L,U,A,B,have
P=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','proof.md')).read()
C=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','cert')
def multiset(W): return Counter(p for w in W for p in desc(w,len(w)-2))
def analyse(name,W,n,parity_odd):
    c=multiset(W); dup=[p for p,k in c.items() if k>1]
    loops={a for a,b in c if a==b}; arcs={p for p in c if p[0]!=p[1]}
    oneway=[p for p in arcs if p[::-1] not in arcs]
    H={tuple(sorted(p)) for p in arcs}; deg=Counter(x for e in H for x in e)
    d=5*len(W)-len(H)-len(loops)*(1 if parity_odd else .5)
    print(name,'words',len(W),'dup',dup[:8],'one-way',oneway[:8],'loops',len(loops),'edges',len(H),'d',d,'deg',[deg[i] for i in range(n)] if n<=24 else sorted(set(deg[i] for i in range(n))))
    return not dup and not oneway
tab=P.split('~~~')[1].strip().split('\n')
printed=[tuple(map(int,h.split())) for l in tab for h in re.split(r'\s{3,}',l.strip())]
cert=[tuple(map(int,l.split())) for l in open(C+'/odd')]
print('table words differing proof.md vs cert/odd:',set(printed)-set(cert),set(cert)-set(printed))
print('PRINTED ok?',analyse('odd table AS PRINTED in proof.md',printed,10,True))
print('CERT ok?',analyse('odd table in cert/odd',cert,10,True))
ev=[tuple((x+t)%20 for x in w) for t in range(0,20,4) for w in [(0,1,5,2,0),(1,10,1,13,9)]]
print('even d=5 ok?',analyse('even',ev,20,False))
for w in range(3,9): # odd zero construction
    W=[]
    for i in range(w): x,y,z=2*i,2*i+1,2*((i+1)%w); W.append((x,y,z,x,y))
    assert analyse(f'odd zero pairs={w}',W,2*w,True)
for r in (17,18,19,23,40):
    W=[]
    for i in range(r):
        a,b,c=[(i+k)%r for k in (5,6,8)]; W+=[(i,a,b,c,i),(r+i,c,b,a,r+i)]
    assert analyse(f'even zero r={r}',W,2*r,False)
# glue 2 copies of d=5 ingredient onto zero construction: total loops, parity, uniqueness
r=250; W=[]
for i in range(r):
    a,b,c=[(i+k)%r for k in (5,6,8)]; W+=[(i,a,b,c,i),(r+i,c,b,a,r+i)]
base=2*r; idx=0
for copy in range(2):
    m={}
    for v in range(20):
        if v%4<2: m[v]=base; base+=1
        else: m[v]=10*idx; idx+=1
    W+=[tuple(m[x] for x in w) for w in ev]
assert analyse('glued',W,base,False)
c=multiset(W); H={tuple(sorted(p)) for p in c if p[0]!=p[1]}; deg=Counter(x for e in H for x in e)
print('all loops',len([1 for a,b in c if a==b])==base,'all odd',all(deg[i]%2 for i in range(base)),'q',base)
# K11, group designs
def dev(rows,n): return Counter(((b-a)%n) for w in rows for a,b in combinations(w,2))
print('K11',dev([(0,1,6,3,10)],11)==Counter(range(1,11)))
for u in (7,9):
    line=[l for l in P.split('\n') if l.startswith(f'|{u}| $(')][0]
    rows=[tuple(map(int,t.split(','))) for t in re.findall(r'\(([\d,]+)\)',line)]
    print('group design',u,dev(rows,5*u)==Counter(x for x in range(5*u) if x%u))
# degree gadget
E=[e for e in combinations(range(13),2) if e not in {(0,1),(0,2),(3,4),(5,6),(7,8),(9,10),(11,12)}]
g=[{('e',e) for e in E if i in e}|({'v'} if i==0 else set()) for i in range(13)]
ed=Counter(frozenset(p) for s in g for p in combinations(sorted(s,key=str),2)); dg=Counter(x for p in ed for x in p)
print('gadget',len(E),{len(s) for s in g},'max edge mult',max(ed.values()),'deg v',dg['v'],{dg[('e',e)] for e in E})
# section 8: arithmetic for a full range of q: every size in [A,B] is reached by parameters, letters fit
def Q(q): return q*((q+1)//2)
mx={s:max(have[5,s]) for s in range(1,10)}
for s in range(1,10): assert mx[s]==B(s) and min(have[5,s])>=A(s),s
first=None
for q in range(10,6000):
    odd=q%2; d0=5*A(q)-Q(q)
    assert d0==({0:0,1:4,2:2,3:4,4:0}[q%5] if odd else {0:0,2:3,4:7,6:7,8:3}[q%10])
    low=set()
    cost={0:0,4:1,2:10,3:2,7:4}[d0]
    # largest contiguous reach
    reach=0
    if odd:
        for k in range(q//10+1): assert k<=reach+1; reach=max(reach,4*k)
    else:
        reach=2
        for k in range(1,q//20+1): assert 3*k<=reach+1; reach=max(reach,8*k)
    hi=d0+5*reach
    s=q%10;R=q-s; ds=5*B(s)-Q(s) if s else 0
    lo=ds+(R if odd else 3*R//2); top=ds+4*R
    assert top==5*B(q)-Q(q),q
    assert (lo-d0)%5==0
    if lo<=hi+5: first=first or q
    else: last=q
print('seams meet for every q in 10..5999 above',last,'(last failure)')
