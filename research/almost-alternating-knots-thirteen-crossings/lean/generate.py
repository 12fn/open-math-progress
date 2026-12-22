import json
K=json.load(open('rows.json'))
words=dict(map(json.loads,open('certs.jsonl')))
P={k:r for k,r,x in map(json.loads,open('ends.jsonl'))}
with open('lean/Main.lean','w') as out:
 def emit(t):print(t,file=out)
 emit(open('lean/Definitions.lean').read())
 for k in ['12n_370','12n_488']:
    W=words[k]
    prefix='w'+k[-3:]
    v=[prefix+'_'+str(i) for i in range(len(W))]
    for a,w in zip(v,W):emit(f'def {a} : Word := {w}')
    tests=[f'valid {v[0]}',f'fits {v[0]} {K[k][2]}']
    for h,(w,z) in enumerate(zip(W,W[1:])):
        if len(w)<len(z):
            tests.append(f'curl {v[h]} {v[h+1]} {z.index(49)}')
            continue
        E={};idx={}
        for i,(x,y) in enumerate(zip(w,w[1:]+w[:1])):
            E[x]=y^2; E[y^2]=x;idx[x]=idx[y^2]=i
        def F(x):return E[x]//4*4+(E[x]+1)%4
        if not h:
            unused=set(E)
            faces=[]
            while unused:
                a=min(unused)
                face=[]
                while a in unused:
                    face.append((a,idx[a]))
                    unused.remove(a)
                    a=F(a)
                faces.append(face)
            tests.append(f'sphere {v[0]} {faces}')
        for a in E:
            b=F(a);c=F(b)
            if F(c)!=a or len({i//4 for i in [a,b,c]})!=3:continue
            r=w.copy()
            for u in (a,b,c):
                i=idx[u];j=(i+1)%len(w)
                r[i],r[j]=w[j],w[i]
            o=z.index(r[0])
            if z[o:]+z[:o]==r:
                tests.append(f'r3 {v[h]} {v[h+1]} {a} {b} {c} {idx[a]} {idx[b]} {idx[c]} {o}')
                break
        else:raise ValueError(w)
    tests.extend([f'fits {v[-1]} {P[k]}',f'alt {v[-1]} 12'])
    for pd in [K[k][2],P[k]]:
        for b in [0,1]:
            adj={}
            for r in pd:
                for a,y in [(r[b],r[b+1]),(r[b+2],r[(b+3)%4])]:
                    adj.setdefault(a,[]).append(y);adj.setdefault(y,[]).append(a)
            cycles=[]
            while adj:
                c=[];a=min(adj)
                while a in adj:
                    c.append(a);x,y=adj.pop(a);a=x if x in adj else y
                cycles.append(c)
            tests.append(f'state {pd} {b} {cycles} {len(cycles)}')
    names=[]
    for i,t in enumerate(tests):
        name=prefix+'check'+str(i)
        emit(f'theorem {name} : ({t}) = true := by decide +kernel')
        names.append(name)
    emit('theorem knot'+k[-3:]+' : '+' ∧\n  '.join('('+t+') = true' for t in tests)+' :=\n  ⟨'+', '.join(names)+'⟩')
    emit('#print axioms knot'+k[-3:])
