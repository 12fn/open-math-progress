"""Exact backwards word enumeration, standard library only. No generator imports."""
import hashlib
import math
import sys

def verify(n,record):
    L=math.lcm(*range(1,n))
    # Each suffix has four entries. U is the negative all-F word.
    # V is the negative sum over G* F* words (one cut).
    # W starts in the free F run with a possible marked switch.
    # Z+W allows a free initial G run before W. See proof.md.
    # Store (Z+W,W,V,U) with explicit (u,v,x) exponents. y follows by degree.
    z0=(n-1)*L
    tail={(0,0,0):(z0,z0,-1,-1)}
    for i in range(n-1,0,-1):
        h=n-1-i
        k=i-1
        c=L//(n-i)
        e=L//i
        new={}
        empty=(0,0,0,0)
        get=tail.get
        for u in range(h+2):
            for v in range(h+2-u):
                prev=empty
                for x in range(h+2-u-v):
                    mid=get((u,v,x),empty)
                    left=get((u-1,v,x),empty)
                    right=get((u,v-1,x),empty)
                    # G=(x+u)*h+y*k and F=x*h+(y+v)*k
                    Z=h*(prev[0]+left[0])+k*mid[0]
                    U=h*prev[3]+k*(mid[3]+right[3])
                    GV=h*(prev[2]+left[2])+k*mid[2]
                    FV=h*prev[2]+k*(mid[2]+right[2])
                    W=h*prev[1]+k*(mid[1]+right[1])+c*FV+e*GV
                    new[u,v,x]=(Z+W,W,GV+U,U)
                    prev=mid
        tail=new
    dig=hashlib.sha256()
    pos=0
    for key,(a,_,_,_) in tail.items():
        if a<0: raise ValueError(('negative',n,key))
        pos+=a>0
        dig.update((str(a)+'\n').encode('ascii'))
    if not pos or record!=f'{n} {pos} {dig.hexdigest()}':
        raise ValueError(f'certificate mismatch for N={n}')
    return pos

def check(path):
    with open(path) as inp:
        lines=inp.read().splitlines()
    if len(lines)!=98: raise ValueError('need sizes 3 through 100')
    total=0
    for n,row in enumerate(lines,3):
        total+=verify(n,row)
        if n%10==0: print(n,total,flush=True)
    print('accepted, positive coefficients',total)

if __name__=='__main__': check(sys.argv[1])
