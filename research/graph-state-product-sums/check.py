"""Independent direct tensor check. No search code, data downloads, or third-party modules."""
from pathlib import Path
from itertools import product
from sys import argv
# Edges grouped as in Danielsen, first representative column, vertex 0 first.
CASES = {
 19: (6,12,'01 25 34,02 14 35,03 12 45'),
 586: (9,32,'06 14 35 78,16 27 48,01 23 58 67,02 37 45 68'),
 3718: (10,64,'04 29 56 78,01 23 45 67 89,18 39 46 57,47 59 68,08 15 26 37 49'),
}
FACTOR={'0':(1,0),'1':(0,1),'+':(1,1),'-':(1,-1)}

def require(ok, msg):
    if not ok: raise ValueError(msg)

def check_rule(n,edges,r,forms):
    # Check the small table of independent sets in the paper proof separately.
    S,T,P,Q=map(lambda w:set(map(int,w)),forms)
    require(S and T and not S&T and S|T<=Q and Q|P<=set(range(n)),'bad supports')
    induced={frozenset(e) for e in edges if set(e)<=Q}
    require(induced=={frozenset((i,j)) for i in S for j in T},'bad induced graph')
    require(not P&(S|T) and all(not set(e)<=P for e in edges),'bad correction')
    require(2**(n-len(Q))+2**(n-len(P)-2)==r,'incorrect formula length')

def check(k,text,single=False):
    n,r,src=CASES[k]
    if single:r={586:48,3718:96}[k]
    edges=[tuple(map(int,pair)) for group in src.split(',') for pair in group.split()]
    specs={(19,12):('0','1','24','015'),(586,48):('0','1','346','0157'),
           (3718,96):('0','1','358','0179'),(586,32):('26','07','138','02467'),
           (3718,64):('06','48','127','03468')}
    check_rule(n,edges,r,specs[k,r])
    rows=text.splitlines()
    require(len(rows)==r, f'{k}: wrong count')
    tensor=[0]*(2**n)
    for row in rows:
        a,w=row.split()
        require(len(w)==n and abs(int(a)) in (1,2),f'{k}: malformed product')
        vector=[int(a)]
        for letter in w:
            vector=[x*y for x in vector for y in FACTOR[letter]]
        tensor=[x+y for x,y in zip(tensor,vector,strict=True)]
    for amplitude,bs in zip(tensor,product([0,1], repeat=n),strict=True):
        goal=1
        for i,j in edges:
            if bs[i] and bs[j]:goal=-goal
        require(amplitude==goal, f'{k}: at {bs} got {amplitude}, expected {goal}')
    # Optional lower bounds from the flattening with first floor(n/2) sites in rows.
    d=2**(n//2)
    width=2**n//d
    matrix=[tensor[i:i+width] for i in range(0,2**n,width)]
    for i,row in enumerate(matrix):
        for prev in matrix[:i]:
            require(sum(a*b for a,b in zip(row,prev))==0,f'{k}: nonorthogonal cut')
    return f'class {k}: all {len(tensor)} amplitudes exact, {d} <= rank <= {r}'

if __name__=='__main__':
    folder=Path(argv[1]) if len(argv)>1 else Path('certificates')
    for k in CASES:print(check(k,(folder/f'{k}.txt').read_text()))

    for k in [586,3718]:print(check(k,(folder/f'{k}-single.txt').read_text(),True))
