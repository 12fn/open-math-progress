# Independent exact/high-precision check of the claimed packing (section 5 of proof.md) in Cartesian coordinates.
from mpmath import mp, mpf, cos, pi, sqrt, matrix
mp.dps=60
q=2*cos(pi/15)
def br(c): return sum(mpf(ci)*q**k for k,ci in enumerate(c))
a=br([-8,-11,2,3]); b=br([4,0,-1,0]); c=br([-7,-4,2,1]); D=br([15,8,-4,-2]); T=br([1,-6,-1,2]); r=br([-4,10,2,-3]); K=br([-4,7,3,-1])/10
M=(3*q**3+11*q**2-11*q-38)/10
print("M",M); print("DK-M",D*K-M)
V=[[(a,1-a,0),(b,1-2*b,b),(0,1-a,a),(c,0,1-c),(1-c,0,c)],
   [(1-a,a,0),(0,1-c,c),(c,0,1-c)[0:0] or (0,c,1-c),(1-a,0,a),(1-2*b,b,b)],
   [(c,1-c,0),(0,a,1-a),(b,b,1-2*b),(a,0,1-a),(1-c,c,0)]]
V.append([V[0][(i+1)%5] for i in range(5)])
# cartesian triangle vertices
Tv=[(1/sqrt(3),mpf(0)),(-1/(2*sqrt(3)),mpf(1)/2),(-1/(2*sqrt(3)),-mpf(1)/2)]
def cart(u): return (sum(u[k]*Tv[k][0] for k in range(3)), sum(u[k]*Tv[k][1] for k in range(3)))
y=K-q/2
A=[tuple((V[2][i][k]+V[3][i][k])/2 for k in range(3)) for i in range(5)]
Bp=[tuple(y*V[1][i][k]+(0,0,1-y)[k] for k in range(3)) for i in range(5)]
def check_poly(Pb,name):
    print(name,"min bary coord",min(min(u) for u in Pb),"bary sums",[float(sum(u)-1) for u in Pb])
    P=[cart(u) for u in Pb]
    sides=[sqrt((P[(i+1)%5][0]-P[i][0])**2+(P[(i+1)%5][1]-P[i][1])**2) for i in range(5)]
    diags=[sqrt((P[(i+2)%5][0]-P[i][0])**2+(P[(i+2)%5][1]-P[i][1])**2) for i in range(5)]
    print(" sides",[mp.nstr(s,25) for s in sides]); print(" diag/side",[mp.nstr(d/sides[0],20) for d in diags],"golden",mp.nstr((1+sqrt(5))/2,20))
    # orientation (signed area)
    ar=sum(P[i][0]*P[(i+1)%5][1]-P[(i+1)%5][0]*P[i][1] for i in range(5))/2
    print(" signed area",ar)
    return P,sides[0]
PA,sA=check_poly(A,"A"); PB,sB=check_poly(Bp,"B")
print("sum sides",sA+sB,"diff from M",sA+sB-M)
# separation: separating axis test over all edge normals of both
def proj(P,n): return [p[0]*n[0]+p[1]*n[1] for p in P]
best=None
for P in (PA,PB):
    for i in range(5):
        ex=P[(i+1)%5][0]-P[i][0]; ey=P[(i+1)%5][1]-P[i][1]; n=(-ey,ex)
        pa=proj(PA,n); pb=proj(PB,n)
        gap=max(min(pb)-max(pa), min(pa)-max(pb))
        best=gap if best is None or gap>best else best
print("best separating-axis gap (>= -1e-50 means interiors disjoint):",best)
# level functional of proof: u2 + T u1
la=[u[2]+T*u[1] for u in A]; lb=[u[2]+T*u[1] for u in Bp]
print("max level A",max(la)," min level B",min(lb))
print("float sides", float(sA), float(sB))
