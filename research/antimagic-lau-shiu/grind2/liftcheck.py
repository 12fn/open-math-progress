"""Independent small-template verification. No calls into the lift algorithm."""
import json
from pathlib import Path
from check import check

def require(condition):
    if not condition:raise ValueError('bad template')

def array(a,b,m,mode,seq,cols=None):
    n=a*b
    d=abs(m+1-2*b)
    M=cols or m
    require(len(seq)==(2*M+1)*n)
    S=[seq[:n],seq[n:3*n]]+[seq[j*n:j*n+n] for j in range(3,2*M+1)]
    for X in S:
        require(all(type(x)==int for x in X))
        require(sorted(X)==list(range(len(X))))
    # u and v positions, in the order of the input blocks
    expected_u=(-5,5,-9,-11)
    expected_v=(-7,7,9,11)
    layout=[(-7,7,9,11),(7,-7,9,11),(7,-7,11,9),(9,11,-7,7),(9,11,7,-7)]
    special=(b,m)==(5,6)
    if special:
        # Column differences sum to zero. The u contribution uses each row's full set.
        for j in range(4):
            require(sum(expected_u[(i+j)%4]+layout[i][j] for i in range(5))==0)
        require(sum(expected_u)+3+5+7+9+11-3==12)
    else:
        J=m*(3*m+4-4*b)//2 if m<2*b else ((m+1)*(4*b-1-m)-1)//2
        sums={0}
        for j in range(1,m):
            sums|={x+2*j+1 for x in sums}
        require(J in sums)
    for c in range(a):
        s=(-1)**c
        w=(-1)**(c//2) if mode else 0
        col=[0]*M
        for i in range(b):
            z=c*b+i
            for v in (0,1):
                endpoint=2*S[0][z]-n+1
                for j in range(M):
                    if j==0:
                        rank=S[1][v*n+z]
                        value=2*rank-2*n+1
                    else:
                        slot=j
                        if special and j>1:
                            slot=2+(expected_u.index(expected_u[(i+j-2)%4]) if not v
                                    else expected_v.index(layout[i][j-2]))
                        rank=S[2*slot+v][z]
                        value=2*rank-n+1
                    endpoint+=value
                    col[j]+=value
                require(endpoint==(d if v else -d-2*s))
        require(col==[2*s,2*(s+n*w)]+[2*s]*(M-2))
    if mode:
        for k in [0,2,3]:
            for i in [0,1]:
                before=[];after=[]
                for c in range(a):
                    x=S[k][c*b+i]
                    w=(-1)**(c//2)
                    before.append(x)
                    after.append(x+(1 if k==0 else -1)*w*(n//2))
                require(sorted(before)==sorted(after))

def certificates(records,verify_group):
    lifts=records('lift')
    required=set()
    for b in [3,5,7]:
        for m in range(2,4*b,2):
            if 4*b-3*m>4:continue
            if (b,m) not in [(3,8),(3,10)]:required.add((2,b,m,0))
            required.add((4,b,m,0))
            if (b,m)==(3,10):required.update(((8,3,10,0),(8,3,10,1)))
            else:required.add((4,b,m,1))
    require(len(required)==len(lifts) and {tuple(x[:4]) for x in lifts}==required)
    for z in lifts:array(*z)
    bad=lifts[0]
    bad[-1][0],bad[-1][1]=bad[-1][1],bad[-1][0]
    try:array(*bad)
    except ValueError:pass
    else:raise RuntimeError('mutated lift accepted')
    red=records('reduced')
    require(sorted(m for m,L in red)==[8,10])
    for m,L in red:array(2,3,m,0,L,6)
    B=records('end')
    require({(h,y,r) for h,y,r,z in B}=={(3,y,r) for y in [11,13] for r in range(3,19,2)})
    for row in B:verify_group(row)
    print('Verified',len(lifts),'lifting templates, reduced arrays and short end groups.')

def check_patch(P):
    for t in (5,6):
        zset=set()
        for side in (0,1):
            R=[(i,j,z) for s,i,j,z in P[t] if s==side]
            require(sorted(i for i,j,z in R)==list(range(t)))
            require(sorted(max(j,-1-j) for i,j,z in R)==list(range(t)))
            for i,j,z in R:
                require(abs(2*(i+j-z)+1)==2*t+1)
                zset.add(z)
        require(zset==set(range(3*t+1))-set(range(t,3*t+1,2)))

def run(wide):
    from lifting import lift,PATCH
    check_patch(PATCH)
    count=0
    for a in range(2,130 if wide else 22,2):
        for b in (3,5,7):
            for m in range(2,4*b,2):
                if 4*b-3*m<=4:
                    check(a,b,m,lift(a,b,m),3)
                    count+=1
    print('Verified',count,'lifted or direct small-b examples.')
