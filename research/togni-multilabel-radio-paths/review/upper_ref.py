def chk(k,s,d,m,n):
    pts=[(i,s*j+(d*i)%s) for i in range(n) for j in range(m)]
    assert max(y for _,y in pts)<=s*m-1
    return all(abs(a[0]-b[0])+abs(a[1]-b[1])>=k+1 for x,a in enumerate(pts) for b in pts[:x])
for k,s,d in ((2,5,2),(3,8,3),(4,13,5),(6,25,7)):
    print(k,s,d,[chk(k,s,d,m,70) for m in (1,2,3)])
# lattice <(4,0),(2,2)> in 8m-1 rows: avg m per column, pairwise distance>=4
for m in (1,2,3):
    H=8*m-1; n=40
    pts=[(x,y) for x in range(n) for y in range(H) if x%2==0 and (y-(x%4))%4==0]
    ok=all(abs(a[0]-b[0])+abs(a[1]-b[1])>=4 for i,a in enumerate(pts) for b in pts[:i])
    print("lattice m=%d: valid=%s points=%d m*n=%d"%(m,ok,len(pts),m*n))
