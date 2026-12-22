"""Small independent checks. 1 witnesses, 2 literal poster reading, 3 definition equivalence by brute force, 4 phi in Q5."""
import json,itertools
from pathlib import Path
from collections import Counter
from ortools.sat.python import cp_model
from bounds import phi,two
def D(x,y): return sum(a!=b for a,b in zip(x,y))
def good(ws): return all(D(x,y)>=2 for x,y in itertools.combinations(ws,2))
def tree_ok(ws):
    """Build the trie completed by missing children and test the paper's strict-HHT bullets directly."""
    nodes={w[:i] for w in ws for i in range(len(w)+1)}; S=set(ws)
    if len(S)!=len(ws): return False
    full=set(nodes)
    for v in nodes:
        if v not in S: full|={v+'0',v+'1'}
    kids=lambda v:(v+'0' in full or v+'1' in full)
    if any(kids(w) for w in S): return False
    flip=lambda v,i:v[:i]+('1' if v[i]=='0' else '0')+v[i+1:]
    for w in S:
        for i in range(len(w)):
            e=flip(w,i)
            if e in full and (kids(e) or e in S): return False
    # partition: every node is an ancestor-or-self of a symbol or a (non-symbol) leaf
    return all(v in nodes or not kids(v) for v in full)
for h in (7,8,9,11):
    M=2**(h-1); odd=[format(v,f'0{h}b') for v in range(2**h) if bin(v).count('1')%2]
    U=[w for w in odd if w.count('1')==1]; S=[w for w in odd if w.count('1')>1]
    A=S+[u+e for u in U for e in('00','11')]; B=S+[u+e for u in U[1:] for e in('00','11')]+[U[0]+'0','0'*h+'10']
    if h<=9: assert good(A) and good(B)
    assert tree_ok(A) and tree_ok(B); assert len(A)==len(B)==M+h
    print('witness',h,M+h,sum(map(len,B)),sum(map(len,A)),sorted(Counter(map(len,B)).items()))
    c=json.loads(Path(f'../certificates/{h}.json').read_text()); assert tree_ok(c['two']) and tree_ok(c['three']) and len(c['three'])==M+h
# 3: pairwise condition <=> tree condition on every set of <=4 words of length<=3 
W=[''.join(p) for l in (1,2,3) for p in itertools.product('01',repeat=l)]; n=0
for k in (2,3,4):
    for c in itertools.combinations(W,k):
        assert good(c)==tree_ok(c); n+=1
print('definition equivalence on',n,'sets')
# 2: poster's sentence read literally: every one-bit flip of every symbol is itself a leaf => cross-length distance >=3
def min_total(N,levels,literal):
    m=cp_model.CpModel(); w=[''.join(p) for l in levels for p in itertools.product('01',repeat=l)]
    x={a:m.NewBoolVar('') for a in w}
    for a,b in itertools.combinations(w,2):
        if D(a,b)<(3 if literal and len(a)!=len(b) else 2): m.AddBoolOr([x[a].Not(),x[b].Not()])
    m.Add(sum(x.values())==N); m.Minimize(sum(len(a)*x[a] for a in w))
    S=cp_model.CpSolver(); S.parameters.num_workers=4; S.parameters.max_time_in_seconds=100
    r=S.Solve(m); return S.StatusName(r),S.ObjectiveValue()
print('5 symbols: used reading',min_total(5,range(1,7),False),' literal poster sentence',min_total(5,range(1,7),True),' poster Fig 1(b) says 19')
# 4
def maxfree(a,n):
    m=cp_model.CpModel(); L=[m.NewBoolVar('') for _ in range(2**n)]; F=[m.NewBoolVar('') for _ in range(2**n)]
    for v in range(2**n):
        for i in range(n):
            u=v^(1<<i)
            m.AddAtMostOne([L[v],F[v],L[u]])
    m.Add(sum(L)==a); m.Add(L[0]==1); m.Maximize(sum(F)); S=cp_model.CpSolver(); S.parameters.num_workers=4; S.parameters.max_time_in_seconds=60
    r=S.Solve(m); return S.StatusName(r),int(S.ObjectiveValue())
for a in range(1,17):
    r=maxfree(a,5); assert r==('OPTIMAL',2**5-a-phi(a,5)),(a,r)
print('Korner-Wei formula confirmed in Q5 for all sizes')
