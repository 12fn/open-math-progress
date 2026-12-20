"""Check the variable-width construction by the incidence equations."""
from check import check

def require(test):
    if not test:raise ValueError('variable-width certificate')

def verify(A,e,W,G,R,S):
    require(type(A) is int and A>0 and A%8==0 and e in (0,1))
    require(all(type(x) is int for x in W+G+R+S))
    require(len(S)==48*A and all(abs(y)==1 for y in S))
    require(sum(W)==69*A and all(n in (A,3*A) for n in W))
    require(len(R)==len(G)==69*A)
    require(sorted(zip(G,R))==[(g,j) for g,n in enumerate(W) for j in range(1-n,n,2)])
    for j in range(21):
        n=3*A if j<3 else A
        slots=range(j,69*A,69)
        require(all(W[G[i]]==n for i in slots))
        if j%3==2:continue
        old=[(G[i],R[i]) for i in slots]
        new=[(G[i],R[i]+n*e*(-1)**(i//69)*(1 if j<3 else -1)) for i in slots]
        require(sorted(old)==sorted(new))
    types=set()
    for c in range(A):
        sums=[[0]*3 for i in range(17)]
        for j in range(69):
            k=69*c+j
            u,v=(j,3+j) if j<3 else ((j-3)%6,6+(j-3)//6)
            g=G[k]
            for y in (u,v):
                sums[y][0]+=2*sum(W[:g])+W[g]
                sums[y][1]+=1+R[k]
                if j>=21:sums[y][2]+=W[g]*S[48*c+j-21]
        for v in range(6,9):sums[v][1]-=2*A*e*(-1)**c
        require(all(z==0 for s,t,z in sums))
        colors=[(s,t) for s,t,z in sums]
        if A==8 and e==0:
            low,high,third=(3312,6),(3504,12),(9680,10)
            require(colors==[low if c==0 else high]*3+[third]*3+[high if c==0 else low]*11)
        require(len(set(colors[6:]))==1)
        for i in range(3):require(len({colors[6],colors[i],colors[i+3]})==3)
        types.update(colors)
    require(len(types)==3)
    for a,b in types:
        for c,d in types:
            if (a,b)!=(c,d):require(a!=c and abs(a-c)>abs(b-d))

def run(records,wide):
    arrays=records("widths")
    require({(z[0],z[1]) for z in arrays}=={(8,0)})
    import variable
    for z in arrays:
        verify(*z)
        for h in ([1,3,5,7,11] if wide else [5]):
            a=z[0]*(h+z[1])
            check(a,3,11,variable.three(a),3)
    bad=arrays[0]
    bad[-1][0]*=-1
    try:verify(*bad)
    except ValueError:pass
    else:raise RuntimeError('mutated signs accepted')
    print('Verified',len(arrays),'variable-width templates and their affine sums.')
