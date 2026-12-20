"""Validate the case cover and translate to incidences for check/leaves.cpp.
No input from the search except the candidate proof file.
"""
import sys, subprocess
from itertools import combinations, product

def require(p):
    if not p: raise ValueError('invalid certificate')

# Internally encode r+s*w by 3*r+s with w^2=1+w. External i=w+1.
F=range(9)
A=[[3*((x//3+y//3)%3)+(x%3+y%3)%3 for y in F] for x in F]
M=[[3*((x//3*(y//3)+x%3*(y%3))%3)+
    (x//3*(y%3)+x%3*(y//3)+x%3*(y%3))%3 for y in F] for x in F]
one=3
I=[0]+[M[x].index(one) for x in range(1,9)]
def rep(x):
    a=I[next(i for i in x if i)]
    return tuple(M[a][j] for j in x)
def parse(s):
    require(len(s)==3 and all(c in '012345678' for c in s))
    v=tuple(A[3*(int(c)%3)][M[4][3*(int(c)//3)]] for c in s)
    require(v==rep(v))
    return v
V=sorted({rep(t) for t in product(F,repeat=3) if any(t)})
require(len(V)==91)
def orth(u,v):
    return A[A[M[u[0]][v[0]]][M[u[1]][v[1]]]][M[u[2]][v[2]]]==0
adj={v:frozenset(i for i,u in enumerate(V) if orth(u,v)) for v in V}
def general(t):
    # Three lines are concurrent precisely when one point is incident with three.
    seen=set()
    for a,b in combinations(t,2):
        j,=adj[a]&adj[b]
        if j in seen: return False
        seen.add(j)
    return True

e,f,g,d=map(parse,['100','010','001','111'])
B={e,f,g,d}
def closure(pairs):
    # Three invertible changes fixing the frame setwise, and diagonal
    # scalings sending an extra point to d. Completeness of the generated
    # group is unnecessary. Only positive coverage is used.
    todo=list(pairs)
    done=set()
    while todo:
        pair=todo.pop()
        if pair in done: continue
        done.add(pair)
        for tr in [lambda x,y,z:(y,x,z), lambda x,y,z:(x,z,y),
                   lambda x,y,z:(x,A[x][M[6][y]],A[x][M[6][z]])]:
            todo.append(frozenset(rep(tr(*v)) for v in pair))
        for h in pair:
            require(all(h))
            todo.append(frozenset(rep([M[I[a]][b] for a,b in zip(h,v)])
                                  for v in (pair-{h})|{d}))
    return done

def coverage(cases):
    # Three concurrent and two more, in the exact pencil normalization.
    D={e,f,g,parse('110')}
    C={frozenset(D|{rep((a,b,one))}) for a,b in [(0,one)]+[(one,t) for t in F]}
    require(len(set(cases))==len(cases))
    require({x for x in cases if len(x)==5}==C)
    require(all(len(x)==5 or (len(x)==6 and B<=x and general(x)) for x in cases))
    # Generate *all* possible extras without identifying any symmetries first.
    extra=[v for v in V if v not in B and general(B|{v})]
    wanted={frozenset((x,y)) for x,y in combinations(extra,2) if general(B|{x,y})}
    S=[x-B for x in cases if len(x)==6]
    require(wanted==closure(S))
    print(f'Covered {len(C)} pencil cases and {len(wanted)} unordered frame extensions using {len(S)} six-line cases.',flush=True)

def verify(path,exe):
    lines=open(path,encoding='ascii').read().splitlines()
    require(len(lines)%3==0)
    cases=[frozenset(map(parse,s.split())) for s in lines[0::3]]
    coverage(cases)
    for k,h in enumerate(cases):
        rows=[list(map(parse,r.split(','))) for r in lines[3*k+1].split()]
        allowed=set(V)-{V[i] for l in h for i in adj[l]}
        flat=sum(rows,[])
        require(len(flat)==len(allowed) and set(flat)==allowed)
        require(2<=len(rows)<=10)
        for r in rows:
            require(2<=len(r)<=8 and len(frozenset.intersection(*(adj[x] for x in r)))==1)
        # Order is part of the proof. Use the supplied points only after
        # verifying that they partition precisely the permitted region.
        data=[len(rows), *map(len,rows)]
        for v in flat:
            require(len(adj[v])==10)
            data.extend(sorted(adj[v]))
        proof=lines[3*k+2]
        require(proof and len(proof)%2==0 and all(c in '0123456789abcdef' for c in proof))
        subprocess.run([exe],input=' '.join(map(str,data))+'\n'+proof+'\n',text=True,check=True)
        print('case',k,'verified',len(proof)//2,'terminal masks',flush=True)
    print('All cases impossible.')
if __name__=='__main__': verify(sys.argv[1],sys.argv[2])
