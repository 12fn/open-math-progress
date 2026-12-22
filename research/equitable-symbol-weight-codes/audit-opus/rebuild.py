"""Rebuild every array from the prose of proof.md plus seeds/ only (build.py not read) and compare with cert/
as multisets of columns (column order is irrelevant to every claim)."""
import json, sys, os
from collections import Counter
R=sys.argv[1]; S=R+'/seeds/'
def cert(n): return [tuple(map(int,l.split())) for l in open(f'{R}/cert/{n}.txt')]
def cmp(name,cols):
    W=cert(name); A=Counter(zip(*W)); B=Counter(map(tuple,cols))
    exact=[tuple(c) for c in cols]==list(zip(*W))
    print(name,'EXACT' if exact else 'same columns' if A==B else f'DIFFERENT ({sum((A&B).values())} of {len(W[0])} shared)')
def fromcells(v,cells):   # cells: list (row, points)
    c=[None]*v
    for r,b in cells:
        for x in b:
            assert c[x] is None; c[x]=r
    assert None not in c; return c
# --- mixed
def P(s): 
    return [(i//3)*3+(i+1)%3 if i<s//3*3 else i for i in range(s)]
for q in (12,13):
    n=2*q+1; perms=[list(map(int,l.split())) for l in open(S+f'power{q}.txt')]
    pp,pr=P(n),P(q); cols=[]
    for j in range(7):
        g=[perms[j][2*i:2*i+2] for i in range(q)]; g[-1]=perms[j][2*q-2:]
        c=fromcells(n,[((i+3*j+q-12)%q,b) for i,b in enumerate(g)])
        for _ in range(3):
            cols.append(c); d=[0]*n
            for x in range(n): d[pp[x]]=pr[c[x]]
            c=d
    if q==13:
        for b in (0,1):
            c=[0]*27
            for a in range(9):
                for t in range(3):
                    u=(a-b)%9; c[3*a+t]=12 if u==0 else 3*((u-1)//2)+t
            cols.append(c)
    cmp(f'P{q}',cols)
# --- cyclotomic
for p,B,c in ((31,[1,2,4,8,16],11),(61,[1,33,5,16,8],52)):
    K=sorted({pow(x,5,p) for x in range(1,p)}); cols=[]
    for a in range(p):
        cells=[(a,[p*j+a for j in range(5)])]
        for j,h in enumerate(B):
            for k in K: cells.append(((a+h*k*c)%p,[p*j+(a+h*k*y)%p for y in B]))
        cols.append(fromcells(5*p,cells))
    for b in range(4):
        for s in range(p):
            if (b,s)!=(0,0): cols.append([(x+(j+1)*s+b*(j+1)**2)%p for j in range(5) for x in range(p)])
    cmp(f'D{p}',cols)
# --- cyclic 21, 26
H=["000000","001122","010221","012012","022101","021210"]
for m in (21,26):
    p=(m-1)//5; L=[list(map(int,l.split())) for l in open(S+f'plane{m}.txt')]; cols=[]
    d=[l[0] for l in L]
    for a in range(m):
        cells=[(a,[m*j+a for j in range(5)])]
        for j,l in enumerate(L):
            for M,r in zip(l[1:1+p],l[1+p:]):
                cells.append(((a+r)%m,[m*j+(x+a)%m for x in range(m) if M>>x&1]))
        cols.append(fromcells(5*m,cells))
    vs=[]
    if m==21:
        for b in range(2):
            for k in range(6):
                for s in range(7):
                    if (b,k,s)==(0,0,0): continue
                    v=[(7*int(H[j+1][k])+15*((j+1)*s+b*d[j]))%21 for j in range(5)]
                    if (b,k,s)==(1,0,0): v=[(x+19)%21 for x in v]; assert [(x-19)%21 for x in v]==d
                    vs.append(v)
    else:
        c=[1,2,3,5,4]
        for k in range(8):
            for s in range(13):
                if (k,s)==(0,0): continue
                v=[(13*(bin(c[j]&k).count('1')%2)+14*((j+1)*s+(k==1)*d[j]))%26 for j in range(5)]
                if (k,s)==(1,0): v=[(x+19)%26 for x in v]; assert [(x-19)%26 for x in v]==d
                vs.append(v)
    for v in vs: cols.append([(x-v[j])%m for j in range(5) for x in range(m)])
    cmp(f'D{m}',cols)
# --- 25
add=lambda x,y:(x%5+y%5)%5+5*((x//5+y//5)%5)
mul=lambda k,x:(k*x%5)%5+5*(k*(x//5)%5)
Bs=[[(h,j) for j,h in enumerate((0,3,5,9,20))]]
for t,h,dd,C in ((1,0,17,(9,10,18,19)),(1,1,18,(0,17,22,24)),(2,1,20,(0,4,17,19)),(2,0,17,(3,12,16,23))):
    Bs.append([(dd,(1-h)*t%5)]+[(add(dd,mul((2*h-1)%5,c)),h*t%5) for c in C])
cols=[]
for eps,rr in ((1,(13,9,20,0,19)),(-1,(16,2,11,20,8))):
    for a in range(25):
        cells=[]
        for i in range(5):
            for k in range(5):
                sh=add(a,k); cells.append((add(sh,rr[i]),[25*(eps*(j+k)%5)+add(x,sh) for x,j in Bs[i]]))
        cols.append(fromcells(125,cells))
for s in range(1,25):
    u,v=s%5,s//5; w=2*v%5+5*u
    cols.append([add(add(x,w),mul(j,s)) for j in range(5) for x in range(25)])
for b,z in ((5,(17,2,21,1,23)),(15,(24,7,13,24,3))):
    for a in range(5):
        for k in range(5):
            cols.append([add(add(add(x,z[a]),mul((j+k)**2%5,b)),a*(j+k)%5) for j in range(5) for x in range(25)])
cmp('D25',cols)
# --- 20
D=json.load(open(S+'pair20.json')); X=lambda x,y,s=1:(x%5+s*(y%5))%5+5*((x//5)^(y//5))
cols=[]
for g0 in (0,4):
    cells=[]
    for i in range(g0,g0+4):
        rec=D['data'][11*i:11*i+11]; g=rec[0]; pts=[(rec[1+2*t],rec[2+2*t]) for t in range(5)]
        for k in range(5): cells.append((X(g*k%5,D['shifts'][i],-1),[(X(x,g*k%5),(j+k)%5) for x,j in pts]))
    for a in range(20): cols.append(fromcells(100,[(X(r,a),[20*j+X(x,a) for x,j in b]) for r,b in cells]))
for i in range(12):
    for s in range(5):
        if (i,s)==(0,0): continue
        cols.append([X(x,(D['b'][i]*s*s+j*s+D['C'][i][j])%5+5*D['T'][i][j],-1) for j in range(5) for x in range(20)])
cmp('D20',cols)
# --- D5
L=open(S+'five.txt').read(); i=L.index(']')+1; perm=json.loads(L[:i]); tab=json.loads(L[i:])
Rm=lambda x,k: 0 if x==0 else (x-1)//4*4+(x-1+k)%4+1
five=[[Rm(tab[perm[Rm(x,k)]][c],-k) for x in range(25)] for k in range(4) for c in range(6)]
cmp('D5',five)
# --- frames
def grp(t):
    if t==27:
        def f(x,y,s): return sum((((x//3**i)%3+s*((y//3**i)%3))%3)*3**i for i in range(3))
    elif t==39:
        def f(x,y,s): return (x%13+s*(y%13))%13+13*((x//13+s*(y//13))%3)
    else:
        def f(x,y,s): return (x+s*y)%t
    return f
for t in [27,28,29,30,31,32,33,34,35,36,38,39,40,42,46,47,48,53,54,55]:
    d=json.load(open(S+f'T{t}.json')); f=grp(t); cols=[]
    sp=0; start=[]
    for r,b in zip(d['rows'],d['blocks']):
        e=[]
        if len(b)==4: e=[5*t+sp]; sp+=1; assert r<t
        start.append((r,b,e))
    assert sp==25
    for a in range(t):
        for b0 in range(5):
            cols.append(fromcells(5*t+25,[(f(r,a,1) if r<t else r,[f(x,a,1)+t*((j+b0)%5) for x,j in b]+e) for r,b,e in start]))
    k=0
    for u in range(5):
        for v in range(5):
            if (u,v)==(0,0): continue
            if 'coef' in d: o=[f(d['S'][d['coef'][j]*(v+u*j)%5],d['Z'][u],1) for j in range(5)]
            else:
                Z=d['Z'][u]
                if 'lastshift' in d and (u,v) in ((0,3),(0,4)): Z=d['lastshift']
                o=[f(d['perms'][j][(v+u*j)%5],Z,1) for j in range(5)]
                if 'replacement' in d and (u,v)==(0,1): o=[d['replacement']]*5
            cols.append([f(x,o[j],-1) for j in range(5) for x in range(t)]+[t+y for y in five[k]]); k+=1
    cmp(f'D{t+5}',cols)
# --- unit frames
for t in (18,21,22,23,26,27,28):
    d=json.load(open(S+f'U{t}.json')); cols=[]
    for a in range(t):
        for b0 in range(5):
            cells=[]
            for i,(r,b) in enumerate(zip(d['rows'],d['blocks'])):
                assert len(b)==(4 if i<5 else 5)
                cells.append(((r+a)%t if r<t else r,[(x+a)%t+t*((j+b0)%5) for x,j in b]+([5*t+i] if i<5 else [])))
            cols.append(fromcells(5*t+5,cells))
    for z in d['Z']: cols.append([(x-z)%t for j in range(5) for x in range(t)]+[t]*5)
    cmp(f'C{t+1}',cols)
# --- near19 from prose
st=[list(map(int,l.split())) for l in open(S+'star19.txt')]; pt=[list(map(int,l.split())) for l in open(S+'partial19.txt')]
cols=[]
for i in range(4):
    rot=lambda j:0 if j==0 else (j-1+i)%4+1
    cells=[]
    for h in (1,7,11):
        for n,rec in enumerate(st):
            r=rec[0]; b=[(rec[1+2*u],rec[2+2*u]) for u in range(5)]
            if i<3 and h==pow(7,i,19) and n<2:
                e=1 if n==0 else -1; r+=e; b=[(x+e,j) for x,j in b]
            cells.append((h*r%19,[(h*x%19,rot(j)) for x,j in b]))
    ctr=[0]*5
    if i<3: h=pow(7,i,19); ctr[0]=-h%19; ctr[1+i]=h
    cells.append((0,[(x,j) for j,x in enumerate(ctr)]))
    for a in range(19): cols.append(fromcells(95,[((r+a)%19,[19*j+(x+a)%19 for x,j in b]) for r,b in cells]))
for l in pt[1:]:
    r,v=l[0],l[1:]
    for k in range(3):
        w=[v[0]]+[v[1+(j-k)%3] for j in range(3)]+[v[4]]; m=pow(7,k,19)
        cols.append([(x-m*w[j]+m*r)%19 for j in range(5) for x in range(19)])
W=[tuple(map(int,l.split())) for l in open(R+'/near19.txt')]
A=Counter(zip(*W)); B=Counter(map(tuple,cols)); print('near19','EXACT' if [tuple(c) for c in cols]==list(zip(*W)) else 'same columns' if A==B else ('DIFFERENT',sum((A&B).values())))
