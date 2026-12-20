"""Independent verification at the end of section 8. Uses doubled integer sums."""
from itertools import product

def verify(a,b,L,H,V):
    def require(ok):
        if not ok:raise ValueError('invalid aggregate targets')
    m=4*b-1
    q=a*b*(2*m+1)
    require(all(type(x)==int and x>0 for x in (L,H,V)))
    require(L<H and V not in (L,H))
    types=[]
    for n,t,u in [(1,H,L),(a-1,L,H)]:
        p2=b*(u+V)-m*t
        require(p2%2==0)
        types.extend([(n*b,n*p2),(n*b*m,n*(2*b*u-p2)),(n*b*m,n*(2*b*V-p2))])
    require(sum(z for k,z in types)==q*(q+1))
    for subset in product([0,1],repeat=6):
        k=sum(t*z[0] for t,z in zip(subset,types))
        val=sum(t*z[1] for t,z in zip(subset,types))
        require(val>=k*(k+1) and val<=k*(2*q-k+1))

def run(records):
    R=records('bound')
    grid=set()
    for b in range(3,17,2):
        for a in range(4,100,2):
            if (a&-a)>=((3*b-1)&-(3*b-1)):
                grid.add((a,b))
    if {(a,b) for a,b,*z in R}!=grid or len(grid)!=len(R):raise ValueError('missing targets')
    for z in R:verify(*z)
    R[0][-1]+=2
    try:verify(*R[0])
    except ValueError:pass
    else:raise RuntimeError('changed target accepted')
    print('Verified',len(R),'boundary targets for the relaxation.')
