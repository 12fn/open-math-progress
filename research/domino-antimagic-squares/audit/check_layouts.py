# Referee's own checker: reads the displayed grids of LAYOUTS.md only.
import re,sys,collections
t=open(sys.argv[1]).read()
for sec in re.split(r'^## ',t,flags=re.M)[1:]:
    n,lo,hi=map(int,re.match(r'Order (\d+) · sums (\d+) through (\d+)',sec).groups())
    L=sec.split('```')[1].strip('\n').split('\n')
    rows=[l.split('|') for l in L if '|' in l]; G=[r[0].split() for r in rows]; pr=[int(r[1]) for r in rows]
    assert len(G)==n and all(len(r)==n for r in G)
    pc=list(map(int,L[[i for i,l in enumerate(L) if l.startswith('--')][0]+1].split())); pd=list(map(int,L[-1].split()[1:]))
    v={};lab=collections.defaultdict(list);holes=set()
    for i in range(n):
        for j in range(n):
            c=G[i][j]
            if c=='..': holes.add((i,j)); v[i,j]=0
            else:
                assert re.fullmatch(r'[A-Za-z][0-6]',c),c
                v[i,j]=int(c[1]); lab[c[0]].append((i,j))
    tiles=[]
    for k,cs in lab.items():
        assert len(cs)==2 and abs(cs[0][0]-cs[1][0])+abs(cs[0][1]-cs[1][1])==1,(n,k,cs)
        tiles.append(tuple(sorted(v[c] for c in cs)))
    assert len(set(tiles))==len(tiles)
    R=[sum(v[i,j] for j in range(n)) for i in range(n)]; C=[sum(v[i,j] for i in range(n)) for j in range(n)]
    d=[sum(v[i,i] for i in range(n)),sum(v[i,n-1-i] for i in range(n))]
    assert R==pr and C==pc and d==pd,(n,R,pr,C,pc,d,pd)
    assert sorted(R+C+d)==list(range(lo,hi+1)) and hi-lo+1==2*n+2
    rot=all((c,n-1-r) in holes for r,c in holes); refl=all((r,n-1-c) in holes for r,c in holes)
    occdiag=sum((i,i) not in holes for i in range(n)),sum((i,n-1-i) not in holes for i in range(n))
    print(n,'tiles',len(tiles),'full set',len(set(tiles))==28,'holes',len(holes),'range',lo,hi,'diag',d,'rot90',rot,'mirror',refl,'covered on diagonals',occdiag,
      'centre hole only',holes=={(n//2,n//2)}, 'fig12' ,n==8 and holes=={(0,0),(0,7),(7,0),(7,7),(3,3),(3,4),(4,3),(4,4)})
for n in range(6,17): print(n,'area ok',n*n>=56,'n(2n-1)',n*(2*n-1),'<=336',n*(2*n-1)<=336)
