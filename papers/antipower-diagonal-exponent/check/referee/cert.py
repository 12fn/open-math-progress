# The word of Section 4 at its TRUE parameters, r >= 2^32. For sampled windows (s,b) the program finds, from the positions
# of the tiles alone, either enough blocks in one tile to force a repeat for all phases, or the exponent cm(m-1)/2p.
# (Lemmas 9 and 10). The printed exponents are least values divided by log r, and 16 is needed.
# It counts blocks from the ends of the intervals and does not use the inequalities of the proof.
import math,random,sys
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def par(r):
    a=int(r/(2**9*math.log(r)));E=r//4096;H=0
    while 4**(H+1)*128<=r:H+=1
    F=r//8;p=[a*4**h for h in range(H+1)];L=[E*x for x in p];S=[L[0]]
    for h in range(1,H+1):S.append(2*S[-1]+L[h])
    return a,E,H,F,p,L,S
def tiles(x0,h,lo,hi,minlev,S,L):
    """parts: level-minlev trees and higher tiles of the level-h tree at x0 meeting [lo,hi)"""
    if x0>=hi or x0+S[h]<=lo:return
    if h==minlev: yield (x0,S[h],h,True);return
    yield from tiles(x0,h-1,lo,hi,minlev,S,L)
    y=x0+S[h-1]
    if y<hi and y+L[h]>lo: yield (y,L[h],h,False)
    yield from tiles(y+L[h],h-1,lo,hi,minlev,S,L)
def blocks(lo,hi,s,b,r): # indices i with [s+ib,s+ib+b) in [lo,hi)
    i0=max(0,-((s-lo)//b)); i1=min(r,(hi-s)//b); return i0,max(i0,i1)
def analyse(r,s,b,P):
    a,E,H,F,p,L,S=P;w=r*b;T=L[H];e=s+w
    if w>=8*T:
        f0=-(-s//S[H]);f1=e//S[H];tr=f1-f0
        best=0
        for h in range(H+1):
            c=(L[h]-7-(b-1))//b          # guaranteed blocks in any periodic part
            m=tr*2**(H-h)
            if c>=1 and m>=2: best=max(best, c*m*(m-1)/(2*p[h]))
        return 'long',best
    # meeting tiles: search with coarse levels; find a repeat certificate inside a single tile
    ans=0;cert=False
    k0=s//S[H]
    for j in range(H+1):
        if S[j]*3000<w: continue
        for k in range(k0,min(F,e//S[H]+1)):
            for (x,l,h,istree) in tiles(k*S[H],H,s,e,j,S,L):
                tl=[(x,l,h)] if not istree else ([(x+S[h-1],L[h],h)] if h else [(x,l,h)])
                for (y,ln,g) in tl:
                    i0,i1=blocks(max(y+7,s),min(y+ln,e),s,b,r);c=i1-i0
                    if c<=a: continue
                    if c>p[g] : cert=True;continue
                    # blocks with an added one: at most (span//p+1) per added one when b<=p
                    span=c*b
                    if b<=p[g] and c-(span//p[g]+1)>a if g and b>1 else c>a: cert=True
        break
    if cert:return 'short-repeat',math.inf
    for j in range(H+1):
        if S[j]*3000<w: continue
        for k in range(k0,min(F,e//S[H]+1)):
            for (x,l,h,istree) in tiles(k*S[H],H,s,e,j,S,L):
                if istree and x>=s and x+l<=e:
                    for g in range(h+1):
                        c=(L[g]-7-(b-1))//b;m=2**(h-g)
                        if c>=1 and m>=2: ans=max(ans,c*m*(m-1)/(2*p[g]))
        if S[j]>w: break
    return 'short-random',ans
for e2 in (32,33,34,35,36,40,45,50,60,80):
    for r in (2**e2, random.randrange(2**e2,2**(e2+1))):
        P=par(r);a,E,H,F,p,L,S=P;n=F*S[H];assert r**4/(2**36*math.log(r))<F*L[H]<=n<r*L[H]/4<r**4 and a>=4
        st={};bad=0;N=1500
        for t in range(N):
            u=random.random();bm=n//r
            b=min(bm,max(1,int(math.exp(random.uniform(0,math.log(bm))))))
            if u<.15:b=random.randint(1,20)
            elif u<.45:
                q=random.choice(L+S+p+[x//r for x in L]+[8*x//r for x in L]+[32*x//r for x in L]+[x//4 for x in L]);b=min(bm,max(1,q+random.randint(-2,2)))
            q=n-r*b;s=random.randint(0,q)
            v=random.random()
            if v<.1:s=0
            elif v<.2:s=q
            elif v<.6: # centre the window at a tile/tree joint
                k=random.randrange(F);x=k*S[H];h=H
                while h and random.random()<.8:
                    h-=1;x+=random.choice((0,S[h]+L[h+1]))
                x+=random.choice((0,S[h]));s=min(q,max(0,x-random.choice((0,r*b//2,r*b,random.randint(0,r*b)))))
            kind,ex=analyse(r,s,b,P)
            z=st.setdefault(kind,[0,math.inf]);z[0]+=1;z[1]=min(z[1],ex/math.log(r))
            if ex<16*math.log(r):bad+=1;print('  LOW',r,s,b,kind,ex/math.log(r))
        print(f'r~2^{math.log2(r):.2f} H={H} a={a} n*log r/r^4=2^{math.log2(n)+math.log2(math.log(r))-4*math.log2(r):.2f} n/r^3=2^{math.log2(n)-3*math.log2(r):.2f}',{k:(v[0],round(v[1],1)) for k,v in st.items()},'low:',bad,flush=True)
