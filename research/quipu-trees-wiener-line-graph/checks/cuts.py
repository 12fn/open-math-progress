"""Standalone cut verifier. Standard library only. No code shared with the generator."""
import sys
from pathlib import Path
from math import comb

def require(b):
    if not b:
        raise ValueError("invalid certificate")

def distances(rows):
    # All tree parents precede their children.
    parent = list(range(-1,len(rows)-1))
    for i,row in enumerate(rows):
        for h in row:
            parent.append(i)
            first = len(parent)-1
            parent.extend(range(first,first+h-1))
    n = len(parent)
    degrees = [0]+[1]*(n-1)
    for p in parent[1:]:
        degrees[p] += 1
    sizes = [1]*n
    blocks = [comb(d,2) for d in degrees]
    m = sum(blocks)
    # Same center: one per pair and one extra for disjoint members.
    # Different centers: separately charge for a missed first edge.
    w2 = sum(comb(t,2)+3*comb(d,4)+(m-t)*comb(d-1,2)
             for d,t in zip(degrees,blocks))
    w = 0
    for u in reversed(range(1,n)):
        w += sizes[u]*(n-sizes[u])
        w2 += blocks[u]*(m-blocks[u])
        p = parent[u]
        sizes[p] += sizes[u]
        blocks[p] += blocks[u]
    return max(degrees),n,m,w,w2

def parse(line):
    return list(map(int,line.split()))

def verify(file):
    lines = Path(file).read_text().splitlines()
    b,D,N,M,W = parse(lines[0])
    require(len(lines)==b+2 and 1<=b<=200 and 3<=D<=60)
    rows = []
    for i,line in enumerate(lines[1:-1]):
        size,*row = parse(line)
        require(size==len(row) and 1<=size<=60 and min(row)>=1)
        require(size+(i!=0)+(i!=b-1)>=3)
        rows.append(row)
    fields,*data = parse(lines[-1])
    require(fields==len(data) and fields in (0,10))
    require(b+sum(map(sum,rows))==N and N<=120000 and M<=120000)
    require(distances(rows)==(D,N,M,W,W))
    if not fields:
        k = D-2
        require(k>=8 and b==k*(k-3)//2+2)
        require(rows[0][0]==1 and rows[-1][-1]==1)
        require([len(g) for g in rows]==[2,1,k]+[1]*(b-4)+[2])
    else:
        # Independent coefficient calculation by summing the changing cuts.
        require(N<=100 and list(map(len,rows)) in ([4],[5],[2,3],[2,1,2]))
        # Recover the base constants in the text from first differences
        # of the two distance sums, one leaf length at a time.
        R = M-N+2
        base = {(4,):(3,0,6,[0]), (5,):(6,0,30,[0]),
                (2,3):(4,1,19,[3,1]), (2,1,2):(3,2,18,[3,2,3])}
        RR,aa,cc,weights = base[tuple(map(len,rows))]
        require(RR==R and aa==b-1)
        recovered=(N-1)**2
        for i,group in enumerate(rows):
            for j,l in enumerate(group):
                longer = [g.copy() for g in rows]
                longer[i][j]+=1
                *_,orig,quad=distances(longer)
                w=quad-orig-R*(l+1)+2*N-1
                require(w==weights[i])
                recovered-=l*w+R*comb(l+1,2)
        require(recovered==cc)
        a,h,c,f,g,z,u,v,p,q = data
        require(z==h*h-a*c and u==f and v==h*f-a*g)
        require(min(a,-h,z,u,v,p-1,q)>0 and p*p-z*q*q==1)
        for x in range(3):
            for y in range(3):
                varied = [[l+y for l in group] for group in rows]
                varied[0][0] += x-y
                *_,left,right = distances(varied)
                require(2*(right-left)==a*x*x+2*h*x*y+c*y*y+f*x+g*y)
    print("CUT OK",file,D,N,M,W)

if __name__=='__main__':
    try:
        require(len(sys.argv)>1)
        for filename in sys.argv[1:]:
            verify(filename)
    except (ValueError,IndexError,OSError) as e:
        sys.exit("REJECT "+str(e))
