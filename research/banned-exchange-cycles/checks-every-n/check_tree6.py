"""Independent check of a witness tree for Theorem 33: every arc lies in a legal cycle of length <= LL, but 0->1 in none shorter
than LL, is impossible when RI-worst never fails.  Standard library only.  Nothing is taken from the prover but the certificate.
Every rule clause used is checked from the definition: for every family of legal cycles on the union digraph that is compatible
with the clause a market and an improvement are found that lower the worst core allotment.
usage: check_tree6.py [-j PROCESSES] FILE        or, for a tree in several parts, all parts in order:  check_tree6.py c6-1.jsonl.xz ...
exit code 0: the tree is correct and has the expected size.  3: the checker rejects the certificate and says why.  Else: a crash."""
import json,sys,os,itertools,lzma,contextlib,multiprocessing as mp
if not __debug__: sys.exit('run without -O')
class Rejected(Exception): pass
def need(x,*why):
    if not x: raise Rejected(' '.join(map(str,why)))
# size of the three published trees: nodes, refuted types, rule clauses, families of legal cycles tried, leaves settled by n = 6
EXPECT={4:(11,102,111,226,0),5:(41,2652,1445,4420,0),6:(349,227184,24180,162570,1)}
def nm(c):
    c=tuple(c); k=min(range(len(c)),key=lambda j:str(c[j])); return c[k:]+c[:k]
arcs=lambda c:[(c[j-1],c[j]) for j in range(len(c))]
def cycles(A):
    su={}
    for a,b in A: su.setdefault(a,set()).add(b)
    V=sorted(su,key=str); ix={v:i for i,v in enumerate(V)}; out=set()
    def go(p):
        for y in su.get(p[-1],()):
            if y==p[0]: out.add(nm(p))
            elif y not in p and ix[y]>ix[p[0]]: go(p+[y])
    for v in V: go([v])
    return out
# ---- definition of the strong core, single union digraph
def strongcore(leg,rank):          # rank[a] = dict object -> place; own object is last
    acc=[c for c in leg if all(b in rank[a] for a,b in arcs(c))]; W=lambda a,o: rank[a].get(o,99)
    allo=[()]
    for c in acc: allo+=[S+(c,) for S in allo if all(not set(c)&set(d) for d in S)]
    res=[]
    for S in allo:
        z={a:b for c in S for a,b in arcs(c)}
        if not any(all(W(a,b)<=W(a,z.get(a)) for a,b in arcs(c)) and any(W(a,b)<W(a,z.get(a)) for a,b in arcs(c)) for c in acc): res.append(z)
    return res
def violated(leg,A):
    su={}
    for a,b in A: su.setdefault(a,[]).append(b)
    ag=sorted(su,key=str)
    for pr in itertools.product(*[list(itertools.permutations(su[a])) for a in ag]):
        full={a:{o:j for j,o in enumerate(p)} for a,p in zip(ag,pr)}; c1=strongcore(leg,full)
        if not c1: continue
        for a,i in A:
            r0=dict(full); r0[a]={o:j for o,j in full[a].items() if o!=i}   # a accepts i again: an improvement of the object i
            c0=strongcore(leg,r0)
            if c0 and max(full[i].get(z.get(i),99) for z in c1)>max(full[i].get(z.get(i),99) for z in c0): return True
    return False
def canon(cl):              # clause up to names: (premises, conclusions that lie in the union digraph)
    P=[nm(c) for s,c in cl if s<0]; Q={nm(c) for s,c in cl if s>0}
    names=[]; [names.append(x) for c in P for x in c if x not in names]; m={x:i for i,x in enumerate(names)}
    need(P and all(x in m for c in Q for x in c),'badly formed rule clause'); P={nm([m[x] for x in c]) for c in P}; Q={nm([m[x] for x in c]) for c in Q}; A={e for c in P for e in arcs(c)}
    return tuple(sorted(P)),tuple(sorted(q for q in Q if set(arcs(q))<=A))
def clause_ok(key):
    P,Q=map(list,key); A=sorted({e for c in P for e in arcs(c)}); allc=cycles(A); need(set(P)<=allc and set(Q)<=allc,'rule clause names a cycle outside its digraph')
    if set(P)&set(Q): return False,0
    free=sorted(allc-set(P)-set(Q)); f=0
    for k in range(len(free)+1):
        for X in itertools.combinations(free,k):
            f+=1
            if not violated(P+list(X),A): return False,f
    return True,f
# ---- knowledge: legal cycles; banned patterns with wildcards ('*',j), each wildcard = any agent not named in the pattern
wild=lambda x:isinstance(x,tuple) and x[0]=='*'
def match(p,c):
    if len(p)!=len(c): return False
    fx={x for x in p if not wild(x)}
    return any(all((c[(j+k)%len(c)] not in fx) if wild(p[j]) else c[(j+k)%len(c)]==p[j] for j in range(len(p))) for k in range(len(c)))
banned=lambda pats,c: any(match(p,c) for p in pats)
def refute(cl,legal,ban):           # unit propagation and case split
    if any(ban(c) for c in legal): return True
    val={}
    def look(c): return True if c in legal else False if ban(c) else val.get(c)
    while True:
        ch=False; br=None
        for C in cl:
            un=[]; sat=False
            for s,c in C:
                v=look(c)
                if v is None: un.append((s,c))
                elif v==(s>0): sat=True
            if sat: continue
            if not un: return True
            if len(un)==1: val[un[0][1]]=un[0][0]>0; ch=True
            else: br=un[0]
        if not ch: break
    if br is None: return False
    for v in (True,False):
        L=set(legal)|{c for c in val if val[c]}; F={c for c in val if not val[c]}; (L if v else F).add(br[1])
        if not refute(cl,L,lambda c,F=F: c in F or ban(c)): return False
    return True
def node(job):
    """one node; names: slot -> name of the agents known here.  Returns the contexts of the children, the rule instances used and counts."""
    T,names,legal,pats,LL,SW=job; T=json.loads(T) if isinstance(T,str) else T; used=set(); kids=[]; st=dict(refuted=0,maxnew=0,covered=0)
    fresh=itertools.count(max(list(names.values())+[LL-1])+1)
    if 'covered' in T:        # all arcs among the named agents are used by legal cycles among them: the computation for n = 6 applies
        V=list(names.values()); cov={a for q in legal if set(q)<=set(V) for a in arcs(q)}
        need({0,1}<=set(V) and len(set(V))==6 and all((x,y) in cov for x in V for y in V if x!=y),'leaf is not covered by the case n = 6'); st['covered']=1; return kids,used,st
    e=tuple(names[x] for x in T['arc']); need(e[0]!=e[1],'arc is a loop'); O=[x for x in names.values() if x not in e]; pats=list(pats); seen=[]
    for rec in T['list']:
        w=[('*',x[1]) if isinstance(x,list) else names[x] for x in rec['w']]; r=sum(map(wild,w)); p=e+tuple(w); seen.append(p); K=list(names.values())
        need(len(set(p))==len(p)<=LL and {x[1] for x in w if wild(x)}==set(range(r)),'badly formed type',p)
        new=rec.get('new',[]); fr=[next(fresh) for _ in range(r)]; st['maxnew']=max(st['maxnew'],r); c=nm([fr[x[1]] if wild(x) else x for x in p])
        if 'known' in rec: need(banned(pats,c) or (not SW and len(c)==2),'type is not banned already:',p)
        elif 'proof' in rec:
            st['refuted']+=1; m={s:x for s,x in names.items() if s not in rec.get('drop',[])}; need(len(new)==r and not set(new)&set(m),'names of new agents clash'); m.update(zip(new,fr))
            cl=[[(s,nm([m[x] for x in cc])) for s,cc in C] for C in rec['proof']]
            used|={canon(C) for C in cl}; need(refute(cl,legal|{c},lambda q: banned(pats,q) or (not SW and len(q)==2)),'the listed rule clauses do not refute type',p)
        else:
            need('child' in rec,'type without a proof and without a child:',p); m={s:x for s,x in names.items() if s not in rec.get('drop',[])}; need(len(new)==r and not set(new)&set(m),'names of new agents clash'); m.update(zip(new,fr)); need(set(m)==set(rec['K']),'child has other agents than stated'); kn=set(m.values())
            kids.append((rec['child'],m,{q for q in legal|{c} if set(q)<=kn},[q for q in pats if all(wild(x) or x in kn for x in q)],LL,SW))
        # from now on p is banned for all agents without a name; for wildcards equal to a named agent it must be known already
        for j,x in enumerate(p):
            if wild(x):
                for y in K:
                    if y not in p:
                        q=[y if t==j else z for t,z in enumerate(p)]; f2=[next(fresh) if wild(z) else z for z in q]; need(banned(pats,f2),'types in the wrong order:',p,y)
        pats.append(p)
    # the list is complete: every cycle through e of length 2..LL, up to names of new agents
    pats2=set(seen); cnt=0
    for l in range(0,LL-1):
        for f in itertools.product([None]+O,repeat=l):
            g=[x for x in f if x is not None]
            if len(set(g))<len(g): continue
            it=itertools.count(); g=e+tuple(('*',next(it)) if x is None else x for x in f); need(g in pats2,'witness type missing:',g); cnt+=1
    need(cnt==len(pats2),'extra witness types')
    return kids,used,st
def load(fns):
    """one nested tree (.json), or all parts of a tree with one line per node (.jsonl.xz), children given by line number"""
    if len(fns)==1 and fns[0].endswith('.json'):
        with open(fns[0]) as f: H=json.load(f)
        return H['LL'],H['swaps'],H['tree'],lambda k:k,None
    N=[]; first=None
    for j,fn in enumerate(fns):          # each part says which part it is, how many there are, and which lines it holds
        with lzma.open(fn,'rt') as f: H=json.loads(f.readline()); L=[l.rstrip('\n') for l in f]
        first=first or H
        need(H['part']==j+1,'part',j+1,'expected, but',fn,'is part',H['part'])
        need(H['parts']==len(fns),H['parts'],'parts needed,',len(fns),'given'); need((H['LL'],H['swaps'],H['nodes'])==(first['LL'],first['swaps'],first['nodes']),'parts of different trees')
        need(H['first']==len(N) and H['lines']==len(L),'part',j+1,'has missing or extra lines'); N+=L
    need(len(N)==first['nodes'],'number of lines is wrong')
    return first['LL'],first['swaps'],0,lambda k:N[k],len(N)
def main(fns,procs=4,log=False):
    LL,SW,start,get,lines=load([fns] if isinstance(fns,str) else list(fns)); W=[('*',j) for j in range(LL)]; tot=dict(nodes=0,refuted=0,maxnew=0,covered=0,clauses=0,families=0); used=set()
    todo=[(start,{i:i for i in range(LL)},{nm(range(LL))},[(0,1)+tuple(W[:l]) for l in range(LL-2)],LL,SW)]
    with mp.Pool(procs) if procs>1 else contextlib.nullcontext() as P:
        im=lambda f,x,c: P.imap_unordered(f,x,c) if procs>1 else map(f,x)
        while todo:         # one level of the tree at a time; a node is checked with the context that its parent gives it
            nx=[]
            for kids,u,st in im(node,[(get(j[0]),)+j[1:] for j in todo],1):
                nx+=kids; used|=u; tot['nodes']+=1; tot['refuted']+=st['refuted']; tot['covered']+=st['covered']; tot['maxnew']=max(tot['maxnew'],st['maxnew'])
                if log: print(tot['nodes'],tot['refuted'],len(used),file=sys.stderr,flush=True)
            todo=nx
        need(lines is None or tot['nodes']==lines,'some lines are not part of the tree'); tot['clauses']=len(used); d=0
        for ok,f in im(clause_ok,sorted(used,key=lambda k:-len(str(k))),8):
            need(ok,'a rule clause is false, or its proof market was not found'); tot['families']+=f; d+=1
            if log and d%500==0: print('clauses',d,tot['families'],file=sys.stderr,flush=True)
    return LL,SW,tot
def expected(LL,SW,tot):
    got=tuple(tot[k] for k in ('nodes','refuted','clauses','families','covered'))
    need(SW and got==EXPECT.get(LL),'size',got,'differs from the expected size',EXPECT.get(LL))
if __name__=='__main__':
    a=sys.argv[1:]; procs=4
    if a[:1]==['-j']: procs=int(a[1]); a=a[2:]
    if not a: sys.exit(__doc__)
    try: LL,SW,tot=main(a,procs,'LOG' in os.environ); expected(LL,SW,tot)
    except Rejected as e: print('REJECTED:',e); sys.exit(3)
    print('OK: tree for length %d with %d nodes, %d refuted types, %d different rule clauses checked on %d families of legal cycles'%(LL,tot['nodes'],tot['refuted'],tot['clauses'],tot['families'])+('; one leaf uses the case n = 6' if tot['covered'] else ''))
