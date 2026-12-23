"""Theorem 5: reads the table out of every-n.md itself. (1) every implication is refuted from the definitions, for every status of the other
cycles in the union; (2) every witness missing from a list is known banned; (3) order; (4) survivors lead to nodes with the right data."""
import os,re,sys,itertools
from eng import *
t=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','every-n.md')).read()
t=t[t.index('**Node 1.**'):t.index('Nodes 3, 6, 9 and 11')]
C=lambda s: norm(tuple(map(int,s)))
nodes={}
for b in re.split(r'\*\*Node (?=\d+\.\*\*)',t)[1:]:
    k=int(b.split('.')[0]); leg=[C(x) for x in re.findall(r'\d+',b.split('Legal:')[1].split('. Arc')[0])]; arc=tuple(map(int,re.search(r'Arc (\d)→(\d)',b).groups()))
    W=[]
    for l in re.findall(r'^\* (.*)$',b,re.M):
        w=re.match(r'\d+',l).group(); m=re.search(r'survives: node (\d+)',l)
        if m: W.append((w,'S',int(m.group(1))))
        else:
            st=[]
            for s in l.split(':',1)[1].strip().rstrip('.').split(';'):
                p,q=s.split('⇒'); st.append(([C(x) for x in re.findall(r'\d+',p)],[C(x) for x in re.findall(r'\d+',q)]))
            W.append((w,'I',st))
    nodes[k]=(leg,arc,W)
imps=set(); bad=0
def cover(c,pat,named):  # cycle c is an instance of pattern pat (unnamed digits free, injective)
    if len(c)!=len(pat): return False
    for r in range(len(c)):
        d=c[r:]+c[:r]; m={}
        if all((x==y if y in named else (x not in named and m.setdefault(y,x)==x)) for x,y in zip(d,pat)) and len(set(m.values()))==len(m): return True
    return False
seen=set()
def visit(k,banned,named,legal):
    global bad
    leg,arc,W=nodes[k]; seen.add(k)
    if set(leg)!=set(legal): print('node',k,'legal data differ',leg,legal); bad+=1
    if not set(arc)<=named: print('arc'); bad+=1
    known=lambda c: (0,1) in ca(c) and len(c)<=3 or any(cover(c,p,nm) for p,nm in banned)
    new=[x for x in range(4,9) if x not in named][:2]; full=[]
    for r in range(0,3):
        for m in itertools.permutations(sorted(named)+new,r):
            if set(m)&set(arc): continue
            u=[x for x in m if x in new]
            if u!=new[:len(u)]: continue
            full.append(arc+m)
    listed=[tuple(map(int,w)) for w,_,_ in W]
    for f in full:
        if f not in listed and not known(norm(f)):
            print('node',k,'missing witness',f); bad+=1
        if f in listed and known(norm(f)): print('  note: listed though known banned',k,f)
    for f in listed:
        if f not in full: print('node',k,'odd witness',f); bad+=1
    key=[(len(f),sum(x not in named for x in f)) for f in listed]
    if key!=sorted(key): print('order',k); bad+=1
    for w,ty,x in W:
        f=norm(tuple(map(int,w)))
        if ty=='S':
            n2=named|set(f); visit(x,list(banned),n2,list(legal)+[f])
        else:
            L=set(legal)|{f}
            for j,(p,q) in enumerate(x):
                if not set(p)<=L: print('premise not legal',k,w,p); bad+=1
                imps.add((tuple(sorted(p)),tuple(sorted(q))))
                op=[c for c in q if not known(c)]
                if j<len(x)-1:
                    if len(op)!=1: print('step',k,w,op); bad+=1
                    L|=set(op)
                elif op: print('open end',k,w,op); bad+=1
        banned.append((f,frozenset(named)))
visit(1,[],{0,1,2,3},[(0,1,2,3)])
print('nodes visited',sorted(seen),'structure problems',bad,'different implications',len(imps))
tot=0
for p,q in sorted(imps):
    ag=sorted({x for c in p for x in c}); r={a:i for i,a in enumerate(ag)}; f=lambda c:norm(tuple(r[x] for x in c)); n=len(ag)
    arcs=set().union(*[ca(f(c)) for c in p]); al=cyc(n,arcs); P=[f(c) for c in p]; Q=[f(c) for c in q if set(c)<=set(ag)]
    if len(P)==1: P=P*1
    if any(c not in al for c in Q) or len(Q)!=len(q): print('conclusion outside union',p,q); bad+=1
    fr=[c for c in al if c not in P and c not in Q]
    for z in itertools.product((0,1),repeat=len(fr)):
        F=set(P)|{c for c,s in zip(fr,z) if s}; tot+=1; r_=refute(n,F,arcs)
        if r_ in (None,-1): print('NOT REFUTED',p,q,F,r_); bad+=1
print('status assignments refuted from the definitions',tot,'problems',bad)
