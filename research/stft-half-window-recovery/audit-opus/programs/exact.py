# Independent exact check: reads the table printed in proof.md, not the JSON
import re,json
from pathlib import Path
F=Path(__file__).resolve().parent.parent.parent
t=next(b for b in (F/'proof.md').read_text().split('```') if b.startswith('\n0 117479')).strip().splitlines()
assert len(t)==16
N=16;L=4;W=8;M=16
P=[[0]*N for _ in range(N)]
for i,l in enumerate(t):
    v=list(map(int,l.split())); assert len(v)==N-i
    for k,a in enumerate(v): P[i][i+k]=P[i+k][i]=a
x=[-4,1,-3,-4,3,-3,4,-4,-1,3,-6,1,2,-2,6,-1]
j=json.load(open(F/'checks'/'certificate.json')); print('json x same',j['x']==x,'json P same',j['upper']==[P[a][b] for a in range(N) for b in range(a,N)])
R=-(-(N+W-1)//L); print('R',R)
w=lambda k:1 if 0<=k<W else 0
# exact in Z[zeta16]=Z[z]/(z^8+1): <A_{rm},B>, r over a much wider range than paper, m=0..16
def meas(B,r,m):
    c=[0]*8
    for a in range(N):
        for b in range(N):
            if w(r*L-a)*w(r*L-b):
                e=m*(b-a)%16
                c[e%8]+= B[a][b]*(-1 if e>=8 else 1)
    return c
ok=all(meas(P,r,m)==[0]*8 for r in range(-3,12) for m in range(17)); print('P invisible at all r in -3..11, m in 0..16:',ok)
print('sections nonempty r:',[r for r in range(-3,12) if any(w(r*L-a) for a in range(N))])
# non-paper variant: cyclic window indices
def cyc(r,d): return sum(P[a][(a+d)%N] for a in range(N) if (r*L-a)%N<W and (r*L-(a+d))%N<W)
print('cyclic-wrap variant invisible?',all(cyc(r,d)==0 for r in range(4) for d in range(16)))
print('trace P',sum(P[a][a] for a in range(N)),'moment',sum(a*P[a][a] for a in range(N)),'|x|^2',sum(a*a for a in x))
# positive definiteness via Bareiss integer minors, reversed ordering too, and largest integer slack
def pd(B):
    n=len(B);B=[r[:] for r in B];prev=1
    for k in range(n):
        if B[k][k]<=0:return False
        for a in range(k+1,n):
            for b in range(k+1,n): B[a][b]=(B[a][b]*B[k][k]-B[a][k]*B[k][b])//prev
        prev=B[k][k]
    return True
def BB(s): return [[100000*x[a]*x[b]+P[a][b]-(s if a==b else 0) for b in range(N)] for a in range(N)]
print('PD at slack 500',pd(BB(500)),'reversed',pd([r[::-1] for r in BB(500)[::-1]]))
lo,hi=500,100000
while hi-lo>1:
    m=(lo+hi)//2
    if pd(BB(m)):lo=m
    else:hi=m
print('largest integer slack',lo,'=> max eig margin',lo/1e5)
# dilation, all L up to 400
def okk(L,k): return all(-(-k*j//L)==-(-j//4) for j in range(16)) and 15*k<4*L
good=[L for L in range(1,401) if any(4*k<=L and 3*L<13*k for k in range(1,L+1))]
print('hyp => embed ok',all(okk(L,k) for L in range(1,401) for k in range(1,L+1) if 4*k<=L and 3*L<13*k))
print('L<=60 covered',[l for l in good if l<=60],'all>=40',all(l in good for l in range(40,401)))
print('covered iff any k embeds:',good==[L for L in range(1,401) if any(okk(L,k) for k in range(1,L+1))])
