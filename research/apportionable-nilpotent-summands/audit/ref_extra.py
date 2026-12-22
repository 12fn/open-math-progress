"""Extra: mu_6 entry control, intertwining M P = P (B + chain), invariance/complement, two-scalar claim, A+N example."""
import sys; sys.argv=[sys.argv[0],'77']
from ref_check import *
c={}
for n in range(1,5):
  for m in range(1,9):
    for mode in ('pm1','mu12','pyth'):
      B=rnd(n,mode); M=step(B,m); S=[x for r in B for x in r]
      ok={mul(s,ZT[2*k]) for s in S for k in range(6)}
      assert all(x in ok for r in M for x in r); c['mu6']=c.get('mu6',0)+1
      if m%2 and n==1: continue
      if m==1: q=2; rows=[[W,Wb]]+[[ONE]]*(n-1); r=0
      else:
        r=m if m%2==0 else m-1; q=r+1
        rows=[[ONE if i%2==0 else neg(ONE) for i in range(q)]]+[[ONE]]*(n-1)
        if m%2: rows[1]=[W,Wb]
      N=n+m; off=[0]
      for v in rows: off.append(off[-1]+len(v))
      assert off[-1]==N
      U=[[ONE if off[j]<=i<off[j+1] else Z0 for j in range(n)] for i in range(N)]
      V=[[rows[j][i-off[j]] if off[j]<=i<off[j+1] else Z0 for i in range(N)] for j in range(n)]
      assert mm(M,U)==mm(U,B) and mm(V,M)==mm(B,V)   # im U and ker V invariant
      ch=[]
      if m==1: ch=[[Wb,neg(W)]+[Z0]*(N-2)]
      else:
        if m%2: ch=[[Z0]*q+[Wb,neg(W)]+[Z0]*(N-q-2)]
        for i in range(1,r+1): ch.append([ONE if a<=q and ((a<=i) if i%2==0 else (a>i)) else Z0 for a in range(1,N+1)])
      assert len(ch)==m
      for k,x in enumerate(ch):
        y=[r0[0] for r0 in mm(M,[[a] for a in x])]
        assert all(z[0]==Z0 for z in mm(V,[[a] for a in x]))
        if k==m-1: assert all(a==Z0 for a in y)
        else:
          p=next(i for i in range(N) if ch[k+1][i]!=Z0); co=mul(y[p],inv(ch[k+1][p]))
          assert co!=Z0 and y==[mul(co,a) for a in ch[k+1]]
      assert rank([list(U[i])+[x[i] for x in ch] for i in range(N)])==N
      c['literal chain']=c.get('literal chain',0)+1
o=ONE; X=[[o,Z0],[o,o]]
assert charpoly(X)==[o,scal(-2),o]
print(c,'PASS')
