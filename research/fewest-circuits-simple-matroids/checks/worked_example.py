"""The example of the README: six species made of H, C, N, with exactly 7 minimal reactions, against 8 for the printed configuration.
A minimal reaction is a set of species whose balance equations have, up to a factor, exactly one solution, with no zero coefficient.
usage: worked_example.py [altered]   (altered: one species is changed, HCN to HC2N, and the claim must be rejected with exit code 3)"""
import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
from fractions import Fraction
from itertools import combinations
from math import lcm
if sys.argv[1:] not in ([],['altered']): sys.exit('usage: worked_example.py [altered]')
def solutions(vs):
    """basis of the solutions x of sum x_i v_i = 0 (reduced echelon form)"""
    k=len(vs); rows=[[Fraction(v[a]) for v in vs] for a in range(3)]; piv=[]
    for c in range(k):
        p=next((i for i in range(len(piv),3) if rows[i][c]),None)
        if p is None: continue
        r=len(piv); rows[r],rows[p]=rows[p],rows[r]; rows[r]=[x/rows[r][c] for x in rows[r]]
        for i in range(3):
            if i!=r: rows[i]=[x-rows[i][c]*y for x,y in zip(rows[i],rows[r])]
        piv.append(c)
    out=[]
    for f in set(range(k))-set(piv):
        x=[Fraction(0)]*k; x[f]=Fraction(1)
        for i,c in enumerate(piv): x[c]=-rows[i][f]
        out.append(x)
    return len(piv),out
def reactions(sp):
    names=list(sp); assert solutions(list(sp.values()))[0]==3
    assert all(solutions([sp[a],sp[b]])[0]==2 for a,b in combinations(names,2)),'two species are proportional'
    out=[]
    for k in range(2,7):
        for S in combinations(names,k):
            _,B=solutions([sp[a] for a in S])
            if len(B)==1 and all(B[0]):
                d=lcm(*(x.denominator for x in B[0])); x=[int(y*d) for y in B[0]]; s=1 if x[0]>0 else -1
                side=lambda e:' + '.join((str(abs(c)) if abs(c)>1 else '')+a for a,c in zip(S,x) if c*s*e>0)
                out.append(side(1)+' = '+side(-1))
    return out
#            H C N
six={'H':(1,0,0),'C':(0,1,0),'N':(0,0,1),'CH':(1,1,0),'CN':(0,1,1),'HCN':(1,1,1)}
if sys.argv[1:]: six['HCN']=(1,2,1)
printed={'H':(1,0,0),'C':(0,1,0),'CH':(1,1,0),'N':(0,0,1),'CN':(0,1,1),'CN2':(0,1,2)}
A=reactions(six); B=reactions(printed)
for t,L in (('the six species '+', '.join(six),A),('the printed configuration, '+', '.join(printed),B)):
    print(f'{t}: {len(L)} minimal reactions'); print('\n'.join('   '+x for x in L))
if len(A)!=7: print('REJECTED: the claim says 7 minimal reactions, found',len(A)); sys.exit(3)
assert A==['H + C = CH','H + CN = HCN','C + N = CN','N + CH = HCN','H + C + N = HCN','H + CN = N + CH','C + HCN = CH + CN'],A
assert len(B)==8
print('ALL CHECKS PASSED')
