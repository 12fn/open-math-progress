# Second program, part 4 of 4. Written by the AI session that refereed the proof; only this header and the lines marked (edit) were changed. (edit: times are not printed)
# Independent check (mpmath.iv, 50 digits, closed forms with own erf series) of everything except the rectangles
from mpmath import iv,mpf,nstr
import sys,time
iv.dps=50; I=iv.mpf; K=int(sys.argv[1]); U=2**22; t0=time.time(); PI=iv.pi; S2=iv.sqrt(2*PI)
class P: pass
def ev(p):
    z=P(); p=I(p); z.p=p
    if p.b==0: z.mu=I(1);z.nu=I(1)/6;z.g=I(0);z.k=I(1);z.mk=None;z.E=I(1);z.a0=I(1);return z
    E=iv.exp(-p/2); t=I(1); s=I(1); j=1
    while True:
        t=t*p/(2*j+1); s+=t; j+=1
        if p.b/(2*j+1)<0.5 and t.b<mpf(10)**-52*s.b: break
    s=s+t*I([0,2]); r=iv.sqrt(p); mu=E*s; f=E/S2; psi=r*mu/S2; A=I(1)/2+psi; Q=I(1)/2-psi; L=iv.log(A/Q)
    z.E=E; z.mu=mu; z.nu=(mu-E)/(2*p); z.g=iv.log(I(2))+A*iv.log(A)+Q*iv.log(Q); z.k=PI*L*f/(2*r); z.mk=z.k*(I(1)/2+1/(2*p))-PI*f*f/(4*p*A*Q); z.a0=z.k/(mu*mu); return z
cx={}
def ex(x): # x integer, unit 2^-22 (or finer: fraction n/2^s)
    if x not in cx: cx[x]=ev(iv.exp(I(x[0])/2**x[1]))
    return cx[x]
def norm(n,s):
    while n%2==0 and s>0: n//=2; s-=1
    return (n,s)
# ---- pairs
pairs=[]; cells=0; T1=1+I(1)/(K-1); mn=mpf(9)
def line(u1,u2,V1,V2,U1,U2,al,be):
    global mn
    v1,v2=V1.p,V2.p; d2=I(u2)-v2; d1=I(u1)-v1
    if abs(d2).a<1e-12: A=(I([min(U2.mk.a,V2.mk.a),V2.mk.b])/2).a
    else: A=((PI*(V2.g-U2.g)+V2.k*d2)/(d2*d2)).a
    if abs(d1).a<1e-12: B=max(U1.nu.b,V1.nu.b)
    else: B=((V1.mu-U1.mu)/d1).b
    q=I(A)*(al/u2+be)*V1.mu*V1.mu/V1.k/(I(B)*I(B))-1
    if q.a>0: mn=min(mn,mpf(q.a)); return True
    return False
def go(u1,u2,xa,xb,s,al,be,cu,d):
    global cells; cells+=1
    for u in (u1,u2):
        if u not in cu: cu[u]=ev(u)
    V1,V2=ex(norm(xa,s)),ex(norm(xb,s))
    if line(u1,u2,V1,V2,cu[u1],cu[u2],al,be): return True
    if d>16: return False
    if u2-u1>=(mpf(V2.p.b)-mpf(V1.p.a))/2: m=(u1+u2)/2; return go(u1,m,xa,xb,s,al,be,cu,d+1) and go(m,u2,xa,xb,s,al,be,cu,d+1)
    return go(u1,u2,2*xa,xa+xb,s+1,al,be,cu,d+1) and go(u1,u2,xa+xb,2*xb,s+1,al,be,cu,d+1)
cu={}
for l in open('pairs.txt'):
    i0,al,be=l.split(); i0=int(i0); al=I(float.fromhex(al)); be=I(float.fromhex(be)); xa=(-21*8192+i0)*512; xb=xa+128*512
    assert al.a>0 and be.a>0; UU=int(mpf(((1-al)/be).b))+2; assert (al+be*UU).a>=1
    u=mpf(0); ok=True
    while u<UU and ok:
        s=mpf(1)/256 if u<.25 else mpf(1)/64 if u<1 else mpf(1)/16
        ok=go(u,u+s,xa,xb,22,al,be,cu,0); u+=s
    if not ok: print('PAIR NOT PROVED',l); sys.exit(1)
    pairs.append((xa,xb,al,be))
print('pairs proved',len(pairs),'cells',cells,'smallest relative margin',nstr(mn,4),flush=True)
# ---- line M*(v)
import bisect
starts=[p[0] for p in pairs]; cm={}; E8=ev(8); a08=E8.a0
assert (a08+I(79)/100*I(11)/10).b<1
def Ms(xa,xb):
    if (xa,xb) in cm: return cm[xa,xb]
    A,B=ex(norm(xa,22)),ex(norm(xb,22)); best=mpf(-1)
    if A.p.a>=8: best=(A.p/10).a
    else:
        C=B if B.p.b<=8 else E8; n=A.g*PI/A.k-A.p; d=1/C.mu-1; Bs=(n/(d*d)).a; f=(T1-I(A.a0.b)).a
        best=(I(Bs)*f-C.p).a if f>0 else mpf(-1)
        if B.p.b>8: best=min(best,(A.p/10).a)
        i=bisect.bisect_right(starts,xa)-1
        if i>=0 and pairs[i][1]>=xb: _,_,al,be=pairs[i]; best=max(best,((T1-I(A.a0.b)-al)/be-B.p).a)
    cm[xa,xb]=best; return best
def low(xa,xb,need,d=0):
    if Ms(xa,xb)>=need: return True
    if d>14 or (xb-xa)%2: print('LOW FAIL',xa/U,xb/U,nstr(need,8),nstr(Ms(xa,xb),8)); return False
    m=(xa+xb)//2; return low(xa,m,need,d+1) and low(m,xb,need,d+1)
n=0; allok=True
for l in open('low.txt'):
    xa,xb,y=map(int,l.split()); need=(iv.exp(I(2*y)/U)*(1+I(10)**-12)).b; n+=1
    if not low(xa,xb,need): allok=False; break
print('boxes below the small-m line checked',n,allok,'v-cells',len(cm),flush=True)
# ---- v<=v0
z=ev(I(8)/(I(K)*(K+1))); b=18*z.mk*z.mu*z.mu; print('B* for v<=v0 >=',nstr(b.a,8),'ln v0',nstr(iv.log(z.p).a,8),'must be > -21'); assert b.a>=8 and iv.log(z.p).a>-21
z=ev(iv.exp(I(3.421875))); print('a0(v_end)*K',nstr((z.a0*K).b,8)); assert (z.a0*K).b<=1
# ---- m>=15
w=9; x=-21*128
while x<3.421875*128:
    A,B=ex(norm(x*2**15,22)),ex(norm((x+1)*2**15,22)); x+=1
    if (B.p*K).b<225: continue
    d=I((B.p/(B.p+100)+iv.exp(-I(25)/2)/(5*S2)).b); assert d.b<.5; w=min(w,(A.g/(-d*iv.log(d)-(1-d)*iv.log(1-d))).a)
print('m>=15: smallest ratio',nstr(w,6)); assert w>1
# ---- pair (0,0.79/v), 8<=v<=14, u<=5.7
Vv=[ev(I(800+4*i)/100) for i in range(151)]; Uu=[ev(I(j)/20) for j in range(115)]; w=9
for i in range(150):
    for j in range(114):
        A,B,a,b=Vv[i],Vv[i+1],Uu[j],Uu[j+1]; D=PI*(A.g-b.g)/A.k+b.p-A.p; q=a.mu/B.mu-1; w=min(w,(I(79)/100/B.p*D-q*q).a)
print('large8: smallest margin',nstr(w,5)); assert w>0
d=I(83)/10; D=(iv.exp(I(45)/100*d)-1)/(I(45)/100)-d; print('v>=14:',nstr((D*I(79)/1400).a,6),'>',nstr(((1/ev(14).mu-1)**2).b,6)); print('ALL OK' if allok else 'FAILED')
