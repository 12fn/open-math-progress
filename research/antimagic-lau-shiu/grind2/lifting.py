from low import tables
from ranks import magic
from even import subset

def lift(a,b,m):
    A=2 if a%4==2 else 4
    if b==3 and m==10 and a%8==0:A=8
    h=a//A
    twist=not h%2
    short=A==2 and b==3 and m>=8
    if short and a==2:
        import json
        from pathlib import Path
        for line in (Path(__file__).with_name("lab")/"grid.jsonl").read_text().splitlines():
            i,j,k,rows=json.loads(line)
            if (a,b,m)==(i,j,k):
                yield from rows
                return
        raise ValueError("missing witness")
    Z=tables("reduced")[m,] if short else tables("lift")[A,b,m,int(twist)]
    N=a*b;d=A*b
    top=m<2*b
    J=m*(3*m+4-4*b)//2 if top else (m+1)*(4*b-1-m)//2
    if (b,m)!=(5,6):
        flip=subset(range(3,2*m,2),J)
    B=list(magic(h))
    paths=[ends(h,t) for t in range(5,(m+3)//2+1)] if short else []
    for c in range(A):
        w=1 if c%4<2 else -1
        for l in range(h):
            # W+ and W- exchange roles in the second half.
            t0,t1,t2=B[l]
            if twist and w<0:
                t2=h-1-t2
                t0,t1=h-1-t1,h-1-t0
            t=[t0,t1,t2]
            for j in range(3,b,2):t.extend([l,h-1-l])
            for i in range(b):
                pos=c*b+i
                z=t[i]
                shift=w*(d//2) if twist and l>=h//2 and i<2 else 0
                row=[1+Z[pos]+d*z+shift]
                prev=row[0]-1
                side=[[None]*m for _ in range(2)]
                for v in range(2):
                    for j in range(m):
                        if j==0:
                            idx=d*(1+v)+pos
                            side[v][j]=m*N+1+Z[idx]+2*d*(z if v==0 else h-1-z)
                            continue
                        if short and j>=6:
                            ix=(c*h+l)*b+i
                            new=N-1-paths[(j-6)//2][ix]
                            old=prev if j==6 or j==7 else N-1-paths[0][ix]
                            val=N-1-new if j%2==v else old
                            gap=2*j+1
                            if (gap in flip)==bool(v):gap=-gap
                            side[v][j]=(m+(gap+1)//2)*N+val+1
                            row[0]=new+1
                            continue
                        idx=d*(1+2*j+v)+pos
                        col=j
                        if (b,m)==(5,6):
                            if j==1:
                                gap=3 if v else -3
                            elif v==0:
                                gap=(-5,5,-9,-11)[j-2]
                                col=2+(j-2-i)%4
                            else:
                                gap=(-7,7,9,11)[j-2]
                                col=2+((0,1,2,3),(1,0,2,3),(1,0,3,2),(2,3,0,1),(2,3,1,0))[i].index(j-2)
                        else:
                            gap=2*j+1
                            if (gap in flip)==bool(v):gap=-gap
                        neg= col==1 or (col in (2,3) and not v) or (col>=4 and ((col%2)^v))
                        k=h-1-z if neg else z
                        side[v][col]=(m+(gap+1)//2)*N+1+Z[idx]+d*k-(shift if j==1 else 0)
                for x,y in zip(*side):row.extend([x,y])
                yield [(2*m+1)*N+1-x for x in row] if top else row

PATCH={
 5:[(0,4,4,14),(1,3,3,12),(1,1,-5,2),(0,3,3,1),(1,4,1,0),
    (1,0,-3,3),(0,2,2,10),(0,0,-2,4),(0,1,-1,6),(1,2,0,8)],
 6:[(0,5,5,17),(1,4,4,15),(1,2,-6,3),(0,0,-5,2),(1,5,2,1),(1,0,-2,5),
    (0,1,-4,4),(1,1,-1,7),(1,3,3,0),(0,4,2,13),(0,3,1,11),(0,2,0,9)]
}
def ends(r,t):
    if r<19:
        R=tables('end')[3,2*t+1,r]
        return [R[3*(2*i+s)+j] for s in range(2) for i in range(r) for j in range(3)]
    a=2*r
    P=[]
    def put(x,y,z):
        row=[x,y,z]
        if 2*sum(row)<3*(a-1):
            row=[a-1-j for j in row]
        P.append(row)
    for side,i,j,z in PATCH[t]:
        x,y=i,r+j
        if side:x,y=y,x
        put(x,y,a-1-z)
    for i in range(t,r-t):
        put(i,r+i,a-1-(2*i-t))
    assert len(P)==r
    return [j*a+(x if sign==0 else a-1-x) for sign in range(2)
            for row in P for j,x in enumerate(row)]
