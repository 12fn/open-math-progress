"""Referee's checker for the certificates of Theorem 33. Written from the definitions; the author's checker was not read before.
A ban is stored as (cycle with wildcards, set X): the cycle is banned for all choices of different wildcard agents OUTSIDE X, X = the agents
named at the node where the ban was made. This is the literal content of the case distinction; the author's wider pattern is never assumed.
usage: tree.py FILE CLAUSE_BINARY"""
import sys,json,itertools,subprocess
W=10**6
def canon(c):
    m=len(c); return min(tuple(c[k:]+c[:k]) for k in range(m))
def load(f):
    if f.endswith('.jsonl'):
        L=open(f).read().splitlines(); return json.loads(L[0]),L[1:],None
    J=json.load(open(f)); return J,[J['tree']],1
class Bad(Exception): pass
def types(K,a,b,L):
    """all paths b -> w -> a with 2+len(w) <= L agents, places in K or new; new agents ('n',0),('n',1),.. in order of appearance"""
    rest=[k for k in K if k not in(a,b)]; out=[]
    def go(w,r):
        out.append(tuple(w))
        if len(w)==L-2: return
        for k in rest:
            if k not in w: go(w+[k],r)
        go(w+[('n',r)],r+1)
    go([],0); return out
def solve(cl,val):
    """is the conjunction satisfiable? cl: list of (premises, conclusions); val: dict cycle->bool, extended by propagation; complete search"""
    val=dict(val)
    while True:
        ch=False; branch=None
        for P,Q in cl:
            if any(val.get(p)is False for p in P) or any(val.get(q)is True for q in Q): continue
            fr=[(p,False) for p in P if p not in val]+[(q,True) for q in Q if q not in val]
            if not fr: return False
            if len(fr)==1: val[fr[0][0]]=fr[0][1]; ch=True
            else: branch=fr[0]
        if ch: continue
        if branch is None: return True
        x,v=branch
        return solve(cl,{**val,x:v}) or solve(cl,{**val,x:not v})
def ckey(P,Q):
    """name-free form of a clause: relabel by first appearance along the premises, minimum over order and rotations"""
    best=None
    for o in itertools.permutations(P):
        for rs in itertools.product(*[range(len(p)) for p in o]):
            nm={}
            seq=[tuple(nm.setdefault(v,len(nm)) for v in p[r:]+p[:r]) for p,r in zip(o,rs)]
            if any(v not in nm for q in Q for v in q): return None
            k=(tuple(canon(s) for s in seq),tuple(sorted(canon(tuple(nm[v] for v in q)) for q in Q)))
            if best is None or k<best: best=k
    return best
class Checker:
    def __init__(s,hdr,nodes,nested):
        s.L=hdr['LL'];s.swaps=hdr['swaps'];s.nodes=nodes;s.nested=nested;s.clauses={};s.raw={};s.st=dict(nodes=0,refuted=0,known=0,kids=0,covered=0,split=0);s.seen=set()
    def banned(s,B,c,memo):
        c=canon(c)
        if c in memo: return memo[c]
        m=len(c);r=False
        for S in range(1<<m):
            p=canon(tuple(W if S>>k&1 else c[k] for k in range(m)))
            for X in B.get(p,()):
                if all(c[k] not in X for k in range(m) if S>>k&1): r=True;break
            if r:break
        memo[c]=r; return r
    def run(s):
        L=s.L; K=list(range(L)); B={}
        for m in range(2,L): B.setdefault(canon((0,1)+(W,)*(m-2)),[]).append(frozenset((0,1)))
        if not s.swaps: B.setdefault((W,W),[]).append(frozenset())
        if L<4: raise Bad('L')
        s.node(s.nodes[0],K,[tuple(range(L))],B)
        if not s.nested and len(s.seen)!=len(s.nodes)-1: raise Bad('unreachable nodes')
    def node(s,N,K,G,B):
        if isinstance(N,str): N=json.loads(N)
        s.st['nodes']+=1; L=s.L; memo={}
        if 'covered' in N:
            arcs={(c[k],c[(k+1)%len(c)]) for c in G for k in range(len(c)) if set(c)<=set(K)}
            if L!=6 or sorted(K)!=list(range(6)) or len(arcs)!=30: raise Bad('leaf')
            s.st['covered']+=1; return
        a,b=N['arc']
        if a==b or a not in K or b not in K: raise Bad('arc')
        want=types(K,a,b,L); got=[tuple(tuple(x) if isinstance(x,list) else x for x in t['w']) for t in N['list']]
        if len(set(got))!=len(got) or set(got)!=set(want): raise Bad('types differ')
        B={k:list(v) for k,v in B.items()}; KF=frozenset(K); fresh=max(K)+1
        for t,w in zip(N['list'],got):
            r=sum(isinstance(x,tuple) for x in w); new=t.get('new',list(range(fresh,fresh+r)))
            if len(new)!=r or len(set(new))!=r or set(new)&KF or t.get('drop'): raise Bad('new names')
            cyc=canon((a,b)+tuple(new[x[1]] if isinstance(x,tuple) else x for x in w))
            kinds=[k for k in('known','proof','child') if k in t]
            if len(kinds)!=1: raise Bad('kind')
            if kinds==['known']:
                if not s.banned(B,cyc,memo): raise Bad('not known to be banned')
                s.st['known']+=1; continue            # already banned: nothing to add
            if kinds==['proof']:
                ag=KF|set(new); cl=[];val={canon(c):True for c in G};val[cyc]=True
                for C in t['proof']:
                    P=[canon(tuple(c)) for g,c in C if g<0];Q=[canon(tuple(c)) for g,c in C if g>0]
                    for c in P+Q:
                        if len(c)<2 or len(set(c))<len(c) or not set(c)<=ag: raise Bad('cycle')
                    cl.append((P,Q)); s.raw.setdefault((tuple(P),tuple(Q)),None)
                for P,Q in cl:
                    for c in P+Q:
                        if s.banned(B,c,memo):
                            if val.get(c): val=None;break   # a legal cycle is banned: contradiction at once
                            val[c]=False
                    if val is None:break
                if val is not None and solve(cl,val): raise Bad('no contradiction')
                s.st['refuted']+=1
            else:
                if sorted(t['K'])!=sorted(K+list(new)): raise Bad('K')
                ch=t['child']
                if not s.nested:
                    if ch in s.seen: raise Bad('node used twice')
                    s.seen.add(ch); ch=s.nodes[ch]
                s.st['kids']+=1; s.node(ch,K+list(new),G+[cyc],B)
            B.setdefault(canon((a,b)+tuple(W if isinstance(x,tuple) else x for x in w)),[]).append(KF); memo={}
        # every legal cycle with at most L agents through a->b is now excluded
def check(f,binary,quiet=False,hdr_nodes=None):
    C=Checker(*(hdr_nodes or load(f))); C.run()
    keys={}
    for (P,Q) in C.raw:
        k=ckey(P,Q)
        if k is None: raise Bad('conclusion outside the premises')
        keys[k]=1
    keys=list(keys); fmt=lambda S:' ; '.join(' '.join(map(str,c)) for c in S)
    r=subprocess.run([binary],input=''.join(fmt(P)+' | '+fmt(Q)+'\n' for P,Q in keys),capture_output=True,text=True)
    o=r.stdout.split()
    if len(o)!=len(keys) or r.returncode: raise Bad('clause program')
    if 'BAD' in o: raise Bad('rule instance not proved: '+str(keys[o.index('BAD')]))
    if not quiet: print(f,'ACCEPTED',C.st,'rule instances',len(C.raw),'up to names',len(keys),r.stderr.strip())
    return C.st
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    try: check(sys.argv[1],sys.argv[2])
    except Bad as e: print(sys.argv[1],'REJECTED:',e); sys.exit(1)
