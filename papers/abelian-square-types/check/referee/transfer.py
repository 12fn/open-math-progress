"""Theorem 2, checked by the AI referee from the proof notes: selection and packing, the upper half,
   the best small pair sets, and the disjoint pairs of r-subsets.
   Adapted: no packages. A test of an argument that the paper only cites is left out."""
import itertools, random, math
random.seed(7)
def sizes(E): return max(len({a for a,b in E}),len({b for a,b in E}),len({a+b for a,b in E})), len({b-a for a,b in E})
# the two small pair sets of the paper
R3=[(a,b) for a in (0,1,3) for b in (0,1,3) if a!=b]; print('0,1,3:',sizes(R3))
E2=[(0,0),(1,0),(0,1)]; print('bit example',sizes(E2))
def construct(E0,t,k,maxk_types=20000):
    d={}
    for a,b in E0: d.setdefault(b-a,(a,b))
    E0=list(d.values()); m0,D0=sizes(E0); H=max(max(abs(2*a),abs(2*b),abs(a+b)) for a,b in E0)
    trip=[]
    for s in itertools.product(E0,repeat=t):
        a=tuple(x[0] for x in s); b=tuple(x[1] for x in s)
        trip.append((tuple(2*x for x in a),tuple(x+y for x,y in zip(a,b)),tuple(2*x for x in b)))
    m=m0**t; D=D0**t; assert len(trip)==D
    assert all(len({z[j] for z in trip})<=m for j in range(3))
    tries=0
    while True:
        tries+=1
        f=[[random.randrange(8*m) for _ in range(t)] for _ in range(2)]
        im=lambda x: tuple(sum(c*y for c,y in zip(g,x)) for g in f)
        cnt=[{} for _ in range(3)]
        for j in range(3):
            for x in {z[j] for z in trip}: cnt[j][im(x)[0]]=cnt[j].get(im(x)[0],0)+1
        dc={}
        for z in trip:
            q=tuple(y-x for x,y in zip(im(z[0]),im(z[2]))); dc[q]=dc.get(q,0)+1
        keep=[]
        for z in trip:
            I=[im(x) for x in z]; q=tuple(y-x for x,y in zip(I[0],I[2]))
            if all(cnt[j][I[j][0]]==1 for j in range(3)) and dc[q]==1: keep.append(I)
        if 2*len(keep)>=D: break
    R=8*m*t*H; B=4*R+1; S=sum(B**i for i in range(k)); L=len(keep)
    assert all(abs(c)<=R for z in keep for p in z for c in p)
    for j in range(3):
        g={}
        for z in keep: assert g.setdefault(z[j][0],z[j][1])==z[j][1]
    assert len({(z[2][0]-z[0][0],z[2][1]-z[0][1]) for z in keep})==L
    pts=[set(),set(),set()]; ty=set(); n=0
    for s in itertools.product(keep,repeat=k):
        Z=[]
        for j in range(3):
            X=4*j*R*S+sum(B**i*s[i][j][0] for i in range(k)); Y=sum(B**i*s[i][j][1] for i in range(k)); Z.append((B*X+Y,B*X-Y)); pts[j].add(Z[-1])
        d1=(Z[1][0]-Z[0][0],Z[1][1]-Z[0][1]); d2=(Z[2][0]-Z[1][0],Z[2][1]-Z[1][1]); assert d1==d2 and min(d1)>0
        ty.add(d1); n+=1
    assert len(ty)==L**k==n
    al=sorted(set().union(*pts)); assert all(p[0]<q[0] and p[1]<q[1] for p,q in zip(al,al[1:]))
    assert max(pts[0])<min(pts[1]) and max(pts[1])<min(pts[2])
    ln=sum(al[-1])-sum(al[0]); assert ln<=20*B*R*S<=20*B*R*B**k
    assert B<=33*m*t*H
    return dict(t=t,k=k,m=m,D=D,L=L,tries=tries,length=ln,types=len(ty)), al, ty
for E,name in ((R3,'R3'),(E2,'bit')):
    for t,k in ((1,1),(1,2),(1,3),(2,1),(2,2),(3,1),(4,1)):
        print(name,construct(E,t,k)[0],flush=True)
# write one packed example as a real word and test designated squares from letters
info,al,ty=construct(E2,1,1)
w=bytearray();cur=al[0];pos={al[0]:0}
for p in al[1:]:
    w+=b'0'*(p[0]-cur[0])+b'1'*(p[1]-cur[1]);cur=p;pos[p]=len(w)
S=[0,*itertools.accumulate(c-48 for c in w)];found=set()
ps=set(al)
for p in al:
    for q in ty:
        a=(p[0]+q[0],p[1]+q[1]); b=(a[0]+q[0],a[1]+q[1])
        if a in ps and b in ps:
            i,h,j=pos[p],pos[a],pos[b]; assert h-i==j-h and S[h]-S[i]==S[j]-S[h]; found.add((j-i,S[j]-S[i]))
print('letter check: word length',len(w),'types found',len(found)); assert len(found)==len(ty)
# upper-bound reduction on random words, alphabets 1..5
for _ in range(1500):
    n=random.randint(2,40); q=random.randint(1,5); w=[random.randrange(q) for _ in range(n)]
    P=[tuple(w[:i].count(c) for c in range(q)) for i in range(n+1)]
    pr=[(P[i],P[i+2*h]) for h in range(1,n//2+1) for i in range(n+1-2*h) if all(x+y==2*z for x,y,z in zip(P[i],P[i+2*h],P[i+h]))]
    ts={tuple(sorted(w[i:i+2*h])) for h in range(1,n//2+1) for i in range(n+1-2*h) if sorted(w[i:i+h])==sorted(w[i+h:i+2*h])}
    A=len({a for a,b in pr});Bn=len({b for a,b in pr});C=len({tuple(x+y for x,y in zip(a,b)) for a,b in pr});D=len({tuple(y-x for x,y in zip(a,b)) for a,b in pr})
    assert max(A,Bn,C)<=n-1 and D==len(ts)
print('upper reduction ok')
# all pair sets in {0,1,2,3}^2
best=(0,None)
G=[(a,b) for a in range(4) for b in range(4)]
for mask in range(1,1<<16):
    E=[G[i] for i in range(16) if mask>>i&1]; m,D=sizes(E)
    if m>1:
        r=math.log(D)/math.log(m)
        if r>best[0]+1e-12: best=(r,E)
print('best on {0..3}^2',best, 'log_3 6',math.log(6,3))
# pairs of disjoint r-subsets of 3r points
for r in (1,2,3):
    pts=range(3*r); E=[(a,b) for a in itertools.combinations(pts,r) for b in itertools.combinations(pts,r) if not set(a)&set(b)]
    v=lambda a:tuple(int(i in a) for i in pts)
    q=(len({a for a,b in E}),len({tuple(x+y for x,y in zip(v(a),v(b))) for a,b in E}),len({tuple(x-y for x,y in zip(v(a),v(b))) for a,b in E}))
    print('disjoint r-subsets',r,q); assert q==(math.comb(3*r,r),math.comb(3*r,r),math.comb(3*r,r)*math.comb(2*r,r))
