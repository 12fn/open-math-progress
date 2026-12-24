"""Theorem 1, checked by the AI referee from the proof notes: steps, length, the 9^k chosen squares.
   Here the points are listed by a binary counter, and the steps between them are computed.
   Adapted: no packages, and all types are counted by count.c instead."""
import itertools, math
def build(k):
    A=[2*4**i-3**i for i in range(k+1)]
    u=[(A[i],A[i]) for i in range(k)]; v=[(2*A[i],2*A[i]+3**i) for i in range(k)]
    def P(z): return (sum(s*u[i][0]+t*v[i][0] for i,(s,t) in enumerate(z)), sum(s*u[i][1]+t*v[i][1] for i,(s,t) in enumerate(z)))
    def T(i): return (sum(u[j][0]+v[j][0] for j in range(i)), sum(u[j][1]+v[j][1] for j in range(i)))
    for i in range(k+1):
        assert T(i)==(A[i]-(3**i+1)//2, A[i]-1)
        assert 2*sum(A[:i])<=3*sum(A[:i])==T(i)[0]<A[i]
    Q=[]
    for c in range(4**k):
        z=[((c>>(2*i))&1,(c>>(2*i+1))&1) for i in range(k)]
        assert sum((s+2*t)*4**i for i,(s,t) in enumerate(z))==c
        Q.append(P(z))
    steps=set()
    for c in range(1,4**k):
        d=(Q[c][0]-Q[c-1][0],Q[c][1]-Q[c-1][1]); b=(c&-c).bit_length()-1; i=b//2
        assert d==(((3**i+1)//2,1) if b%2==0 else ((3**i+1)//2,1+3**i))
    t=T(k); assert Q[-1]==t
    cuts=[(2*x,2*y) for x,y in Q]+[(2*t[0]+x,2*t[1]+y) for x,y in Q]+[(4*t[0]+2*x,4*t[1]+2*y) for x,y in Q]
    out=[];cur=(0,0); assert cuts[0]==cur
    for p in cuts:
        s,o=p[0]-cur[0],p[1]-cur[1]; assert s>=0 and o>=0
        out.append(b'0'*s+b'1'*o); cur=p
    w=b''.join(out); assert cur==(6*t[0],6*t[1])
    return w,P,t
E1=[(a,b) for a in itertools.product((0,1),repeat=2) for b in itertools.product((0,1),repeat=2) if all(x+y<=1 for x,y in zip(a,b))]
assert len(E1)==9 and len({tuple(y-x for x,y in zip(a,b)) for a,b in E1})==9
if __name__=='__main__':
  for k in range(1,6):
    w,P,t=build(k); n=len(w)
    assert n==24*4**k-15*3**k-9==w.count(b'0')+w.count(b'1')
    S=[0,*itertools.accumulate(c-48 for c in w)]
    des=set()
    for z in itertools.product(E1,repeat=k):
        pa=P([x[0] for x in z]); pb=P([x[1] for x in z])
        c0=2*(pa[0]+pa[1]); c1=2*(t[0]+t[1])+sum(pa)+sum(pb); c2=4*sum(t)+2*sum(pb)
        assert 0<=c0<c1<c2<=n and c1-c0==c2-c1 and S[c1]-S[c0]==S[c2]-S[c1]
        des.add((c2-c0,S[c2]-S[c0]))
    assert len(des)==9**k
    print(k,'length',n,'chosen types',len(des),flush=True)
  assert 9**12==282429536481>4**19==274877906944
  for n in list(range(96,20000)):
    k=0
    while 24*4**(k+1)<=n: k+=1
    assert k>=1 and 24*4**k-15*3**k-9<=n<96*4**k and 9**k>(n/96)**math.log(9,4)
  # crossing with constant 1: first k with 9^k > n_k^{3/2}
  k=1
  while 81**k<=(24*4**k-15*3**k-9)**3: k+=1
  print('first k with 9^k>n_k^1.5:',k,'n_k=%.3e'%(24*4**k-15*3**k-9))
