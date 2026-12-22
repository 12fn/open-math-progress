"""Shape supplement + root uniqueness + tail constants, numerically at 50 digits, own bisection."""
import mpmath as mp
mp.mp.dps=50
def Yf(k,t): return (t-k)*t*(t+1)/(1+t-k)-1
def root(f,a,b):
    assert f(a)<0<f(b)
    for _ in range(170):
        m=(a+b)/2
        if f(m)<0:a=m
        else:b=m
    return (a+b)/2
def data(k):
    k=mp.mpf(k)
    g=lambda t:Yf(k,t)-mp.sqrt(1+t/(1+t-k)); h=lambda t:Yf(k,t)-mp.sqrt(1+t)
    l=root(g,k,k+3);u=root(h,k,k+3)
    S=lambda t:t*t*(1-Yf(k,t)/(Yf(k,t)**2-1))
    p=(k+1+mp.sqrt((k-1)**2+4))/2
    return l,u,S(l),S(u),(k-1)**2-(1+p-k)**2,k*k-k**mp.mpf('1.5')-mp.sqrt(k)/2
# root uniqueness: g,h sign change exactly once on fine grid (0,20]
for k in range(1,40):
    k=mp.mpf(k)
    for f in (lambda t:Yf(k,t)-mp.sqrt(1+t/(1+t-k)),lambda t:Yf(k,t)-mp.sqrt(1+t)):
        s=[f(k+mp.mpf(j)/100)>0 for j in range(0,2000)]; assert sum(a!=b for a,b in zip(s,s[1:]))==1
rows=[data(k) for k in range(1,1501)]
def pk(name,v):
    i=max(range(len(v)),key=lambda j:v[j])
    assert all(v[j]<v[j+1] for j in range(i)) and all(v[j]>v[j+1] for j in range(i,len(v)-1)); print(name,'unimodal, peak k=',i+1,mp.nstr(v[i],8),'last',mp.nstr(v[-1],8))
pk('l-k',[r[0]-k for k,r in enumerate(rows,1)]);pk('u-k',[r[1]-k for k,r in enumerate(rows,1)])
pk('U-L',[r[3]-r[2] for r in rows]);pk('U-B',[r[3]-r[5] for r in rows]);pk('L-B',[r[2]-r[5] for r in rows])
for k in range(1,7): r=rows[k-1];print(k,*[mp.nstr(z,8) for z in r])
print('(1) holds k>=36:',all(r[5]-.5<r[2]<r[5]<r[3]<r[5]+.5 for r in rows[35:]),' smallest k from which (1) holds:',max(k for k,r in enumerate(rows,1) if not(r[5]-.5<r[2]<r[5]<r[3]<r[5]+.5))+1)
print('interval vs integers < min(U,P): count per k<=1500 max',max(sum(1 for s in range(int(r[5])-3,int(r[5])+4) if s>=0 and r[2]<s<min(r[3],r[4])) for r in rows))
for k in (10**4,10**6,10**8,10**10):
    l,u,L,U,P,B=data(k);m=mp.sqrt(k); print(k,'m(L-B+1/2)',mp.nstr(m*(L-B+.5),8),'m(U-B)',mp.nstr(m*(U-B),8),'expected 1.625 2.125')
# derivative bounds of shape.md, z in (0,1/16]
mn={};
def track(n,v): a=mn.setdefault(n,[v,v]); a[0]=min(a[0],v);a[1]=max(a[1],v)
def parts(z):
    k=1/z**2; l,u,L,U,P,B=data(k); al=(l-k)/z**3;au=(u-k)/z**3
    return al,au,(l*l-l*mp.sqrt(1+l))-B,U-B,(l*l-l*mp.sqrt(1+l))-L
for j in range(1,161):
    z=mp.mpf(j)/2560; e=mp.mpf(10)**-12
    A=parts(z-e);C=parts(z+e); d=[(c-a)/(2*e) for a,c in zip(A,C)]
    for n,v in zip(("a'_l","a'_u","E'_l","E'_u","J'"),d): track(n,v)
    track("E'_u-E'_l",d[3]-d[2]); track("(E_l-J)'",d[2]-d[4]); track("(U-L)'",d[3]-d[2]+d[4])
for n,v in mn.items(): print(n,[mp.nstr(q,6) for q in v])
print("claimed: .84<a'<1.09, E'>1.78, E'_u-E'_l>-.26, .37<J'<.71")
# density
import math
for K in (10**4,10**5,10**6):
    c=0
    for k in range(4,K+1):
        m=math.sqrt(k); 
        if k<=1500:
            r=rows[k-1]; c+=any(r[2]<s<min(r[3],r[4]) for s in range(int(r[5])-3,int(r[5])+4)); continue
        # frac(B) exactly enough: B=k^2-(k+1/2)sqrt k
        R=math.isqrt(k*(2*k+1)**2*10**16)   # 2*(k+.5)*sqrt k*1e8
        f=(-R%(2*10**8))/(2*10**8)
        c+= f<.5-13/(8*m) or f>1-17/(8*m)
    print('count of k<=',K,c,c/K, 'K/2+ (17/8-13/8)*2*sqrt K =',K/2+math.sqrt(K))
