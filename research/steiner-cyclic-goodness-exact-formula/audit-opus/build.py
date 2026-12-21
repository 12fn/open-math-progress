# Independent rebuild of the constructions in ../proof.md (does not import repo code).
import sys
from itertools import combinations

def U_of(v): return (5*v+19)//18

def ordinary_pairs(s):
    if s==1: return [(1,2)]
    if s==2: return [(1,2),(3,5)]
    if s==3: return [(2,3),(1,4),(5,7)]
    a,b=divmod(s,4)
    T={0:([(a+1,3*a-1,a-1),(5*a+1,7*a-2,a-1),(2,4*a-1,a-1),(4*a,8*a,a+1)],[(1,2*a),(3*a,7*a-1)]),
       1:([(a+2,3*a,a-1),(5*a+3,7*a+2,a),(1,4*a,a),(4*a+2,8*a+2,a)],[(a+1,5*a+2),(2*a+1,4*a+1)]),
       2:([(a+3,3*a+2,a),(5*a+4,7*a+4,a),(1,4*a+3,a+1),(4*a+4,8*a+3,a-1)],[(a+2,5*a+3),(6*a+4,8*a+5)]),
       3:([(a+2,3*a+3,a+1),(5*a+5,7*a+5,a),(1,4*a+3,a),(4*a+4,8*a+5,a)],[(a+1,5*a+4),(6*a+5,8*a+7)])}
    runs,singles=T[b]
    P=[(p+i,q-i) for p,q,L in runs for i in range(L)]
    return P+singles

def variant_pairs(s):
    if s==1: return [(1,3)]
    a,b=divmod(s,4)
    T={0:([(a+1,3*a-1,a-1),(5*a+1,7*a-2,a-1),(2,4*a-1,a-1),(4*a+1,8*a-1,a)],[(4*a,8*a+1),(1,2*a),(3*a,7*a-1)]),
       1:([(a+2,3*a,a-1),(5*a+3,7*a+2,a-1),(1,4*a+1,a+1),(4*a+2,8*a+1,a-1)],[(2*a+1,6*a+3),(5*a+1,5*a+2),(6*a+2,8*a+3)]),
       2:([(a+1,3*a,a),(5*a+3,7*a+3,a),(1,4*a+1,a),(4*a+3,8*a+4,a)],[(4*a+2,6*a+3),(3*a+1,7*a+4)]),
       3:([(a+2,3*a+2,a),(5*a+6,7*a+5,a),(1,4*a+2,a),(4*a+4,8*a+6,a+1)],[(2*a+2,4*a+3),(a+1,5*a+5)])}
    runs,singles=T[b]
    P=[(p+i,q-i) for p,q,L in runs for i in range(max(L,0))]
    return P+singles

def check_pairs(P,s,variant):
    # positions [1,2s-1] + {2s+delta}, differences as claimed
    if variant: delta = 1 if s%4<2 else 0; diffs=set(range(1,s))|{s+1}
    else: delta = 1 if s%4>=2 else 0; diffs=set(range(1,s+1))
    pos=sorted(x for p in P for x in p)
    assert all(a<b for a,b in P), P
    assert pos==sorted(list(range(1,2*s))+[2*s+delta]), (s,variant,pos)
    assert sorted(b-a for a,b in P)==sorted(diffs), (s,variant)

def endpoint_rows(v,s,variant):
    H=(v-1)//2; N=H-2*s
    P=variant_pairs(s) if variant else ordinary_pairs(s)
    check_pairs(P,s,variant)
    return [(b-a,N+a) for a,b in P]

def middle(t,typ,X,Y,e,omit):
    rows=[]
    for j in range(2*t+1):
        if j in omit: continue
        l=(j+t+e)%(2*t+1); m=3*t-j-l
        if typ=='A': rows.append((X+j,Y+m))
        elif typ=='B': rows.append((X+j,Y+l))
        else: rows.append((X+m,Y+l))
    return rows

def middle_entries(t,typ,X,Y,e,j):
    l=(j+t+e)%(2*t+1); m=3*t-j-l
    x,y={'A':(X+j,Y+m),'B':(X+j,Y+l),'C':(X+m,Y+l)}[typ]
    return [x,y,x+y]

COL9={0:"ADF0 ADF2 BCE0 BCE1 CDG0 EBG2 FAG1",1:"ABC0 ABC2 ACD1 BDD1",
 2:"AJM0 AJM2 AKN1 BJO0 CFK0 CFK2 CIM1 DEL0 DHO1 DHO2 FIP0 GEN0 GEN2 GHP1 IBL1 LBP2",
 3:"ABC0 ABC1 ACD2 BDD2",4:"ADF0 ADF1 BCE0 BCE2 CDG0 EBG1 FAG2",
 5:"AFI0 AJM1 BCI2 BHK0 BHK1 CGL1 CGL2 DEJ0 DGM2 EDJ2 EFM0 FAI1 KHL2"}
COL15={0:"AKM1 AKM2 BFI0 BFI1 DEJ0 DEJ2 DFL1 GAI2 GCJ1 GEM0 HBK1 HCL0 HCL2",
 1:"AKM2 BFI0 BFI1 BHK2 CFJ1 CHL0 CHL2 DEJ0 DEJ2 DGL1 GAI2 GEM1 KAM0",
 2:"AIK1 ANP0 ANP2 BHK2 BJN1 CIM0 CJO1 CJO2 DFK0 DGL1 DGL2 EHO0 FEM1 FEM2 HGP1 IBL0",
 3:"AGI1 BFI0 BFI2 BHK1 CFJ2 CHL0 CHL1 DEJ1 DGL2 EDJ0 EGM1 KAM0 KAM2",
 4:"AGI1 BFI0 BFI2 BHK1 CGJ0 CHL1 DEJ1 DEJ2 DFL0 EGM1 HCL2 KAM0 KAM2",
 5:"AIK1 ANP0 ANP2 BHK2 BIL1 CHM0 CJO1 CJO2 DFK0 DGL2 EFM1 EFM2 EIO0 GDL0 GHP1 JBN1"}
SING9={2:"AHK0 AHK2 AIL1 BHL0 CEI0 DDJ0 DFL2 EGM0 EGM1 FBI2 FCJ1 GCK1 JBM2",4:"ACD0 ACD2 BAC0 BBD1"}

def build(v):
    """returns (ordinary_rows, colored_rows[(x,y,color)], coset_flag)"""
    t,r=divmod(v,18); H=(v-1)//2; n,h=divmod(t,2)
    ordr=[]; col=[]; coset=False
    if r in (3,7) or (r==13 and h==1):
        s=t; ordr+=endpoint_rows(v,s,False)
        if r==3: ordr+=middle(t,'A',t+1,3*t,1,{2*t}); coset=True
        elif r==7: ordr+=middle(t,'B',t+1,3*t+2,0,set())
        else: ordr+=middle(t,'A',t+1,3*t+3,0,{n})+[(3*n+2,11*n+10),(6*n+5,8*n+8)]
    elif r==1:
        s=t-1; ordr+=endpoint_rows(v,s,True)
        if h==0: ordr+=middle(t,'B',t,3*t+1,0,{0,n,t,3*n+1})+[(t-1,6*t+2),(3*n,7*n+1),(4*n,8*n+1),(5*n+1,9*n+1)]
        else: ordr+=middle(t,'B',t+1,3*t+1,0,{n,t,3*n+2,2*t})+[(t-1,6*t+2),(3*n+2,7*n+4),(4*n+3,8*n+4),(5*n+4,9*n+5)]
    elif r==13:
        if t==2:
            ordr+=endpoint_rows(v,1,False)+[(2,19),(3,17),(5,13),(4,11),(7,9),(6,8),(10,12)]
        else:
            s=t-1; ordr+=endpoint_rows(v,s,False)
            ordr+=middle(t,'B',t+1,3*t+3,0,{0,t+1,3*n+1,3*n+2})+[(t,6*t+5),(t+1,6*t+7),(4*n+2,6*n+2),(5*n+2,5*n+3),(6*n+3,8*n+3),(7*n+3,7*n+4)]
    elif r in (9,15):
        s=t; ordr+=endpoint_rows(v,s,False); N=H-2*s; c=t%6
        if r==9:
            typ='C' if c==5 else 'A'; X,Y=t+1,3*t+2
            J={0:[n,t],1:[n+1],3:[n+1],2:[0,n,t,3*n+1,2*t],4:[n+1,t-1],5:[0,n-1,t,2*t]}[c]
            extra=[N]
        else:
            typ='A'; X,Y=t+2,3*t+4
            J=[0,n+h,3*n+h+1] if c in (0,1,3,4) else [0,n+h,t,3*n+h+1]
            extra=[t+1,3*t+3,5*t+5,N]
        e=1 if typ=='C' else 0
        J=sorted(set(J))
        ordr+=middle(t,typ,X,Y,e,set(J))
        D=list(extra)
        for j in J: D+=middle_entries(t,typ,X,Y,e,j)
        D.sort(); assert len(set(D))==len(D)
        words=(SING9[t] if (r==9 and t in SING9) else (COL9 if r==9 else COL15)[c]).split()
        for w in words:
            x,y,z=(D[ord(ch)-65] for ch in w[:3]); i=int(w[3])
            assert x+y==z or x+y+z==v, (v,w)
            col.append((x,y,i))
    else: raise ValueError
    return ordr,col,coset

def blocks(v):
    ordr,col,coset=build(v); B=[]
    for x,y in ordr:
        for p in range(v): B.append((p,(p+x)%v,(p+x+y)%v))
    for x,y,i in col:
        for p in range(i,v,3): B.append((p,(p+x)%v,(p+x+y)%v))
    if coset:
        q=v//3
        for p in range(q): B.append((p,p+q,p+2*q))
    return B

def verify(v):
    B=blocks(v); U=U_of(v)
    assert len(B)==v*(v-1)//6, (v,len(B),v*(v-1)//6)
    seen=bytearray(v*v)
    for b in B:
        assert len(set(b))==3, (v,b)
        for a,c in combinations(b,2):
            k=min(a,c)*v+max(a,c)
            assert not seen[k], (v,'dup pair',a,c); seen[k]=1
    # every pair exactly once follows from count + no dup; double-check
    assert sum(seen)==v*(v-1)//2
    # minimal containing window length in natural cyclic order
    mw=v
    for b in B:
        s=sorted(b); g=[s[1]-s[0],s[2]-s[1],v-s[2]+s[0]]
        mw=min(mw,v-max(g)+1)
    good=mw-1   # largest k with no block inside any k consecutive positions
    return good,U

if __name__=='__main__':
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    bad=0;cnt=0
    for v in range(lo,hi+1):
        if v%6 not in (1,3) or v<37: continue
        good,U=verify(v); cnt+=1
        if good!=U: bad+=1; print('MISMATCH',v,good,U)
    print('checked',cnt,'orders',lo,'..',hi,'mismatches',bad)
