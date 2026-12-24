# Second program, part 1 of 4. Written by the AI session that refereed the proof; only this header and the lines marked (edit) were changed.
# Writes table.txt in the current folder. Needs mpmath.
# Independent tables: Taylor coefficients of G(s)=ln2-h(Phi(s)) and psi(s)=Phi(s)-1/2 at cell centres, with interval remainders. mpmath.iv, 160 digits.
# G'=phi L, L'=phi/(Phi Q), phi'=-s phi. No formula shared with iv.h.
from mpmath import iv,mp,mpf,nstr
iv.dps=160; mp.dps=160
N=14; I=iv.mpf; R2P=iv.sqrt(2*iv.pi)
def psi_pt(s): # s>=0 rational point (exact binary)
    s=I(s); 
    if s.b==0: return I(0)
    p=s*s; t=s; S=t; j=1; pb=p.b
    while True:
        t=t*p/(2*j+1); S+=t; j+=1
        if pb/(2*j+1)<0.5 and t.b<mpf(10)**-158: break
    return iv.exp(-p/2)/R2P*(S+t*I([0,2]))
def coeffs(s,Phi,Q,phi0,n):
    # power series at base s (point or interval), orders 0..n
    ph=[phi0]; 
    for j in range(n+1): ph.append(-(s*ph[j]+(ph[j-1] if j else 0))/(j+1))
    P=[Phi]+[ph[j]/(j+1) for j in range(n+1)]; q=[Q]+[-ph[j]/(j+1) for j in range(n+1)]
    # phi/Phi and phi/Q as quotients
    def quo(a,b):
        c=[]
        for j in range(n+1): c.append((a[j]-sum((b[i]*c[j-i] for i in range(1,j+1)),I(0)))/b[0])
        return c
    d=[x+y for x,y in zip(quo(ph,P),quo(ph,q))]  # L' = phi/Phi+phi/Q
    L=[iv.log(Phi/Q)]+[d[j]/(j+1) for j in range(n)]
    dG=[sum((ph[i]*L[j-i] for i in range(j+1)),I(0)) for j in range(n)]
    g0=iv.log(I(2))+Phi*iv.log(Phi)+Q*iv.log(Q)
    return [g0]+[dG[j]/(j+1) for j in range(n)],[Phi-I(1)/2]+[ph[j]/(j+1) for j in range(n)]
def out(x):
    a=mpf(x.a);b=mpf(x.b); e=mpf(10)**-30; a=a-abs(a)*e-mpf(10)**-300; b=b+abs(b)*e+mpf(10)**-300
    return nstr(a,36,min_fixed=1,max_fixed=0)+' '+nstr(b,36,min_fixed=1,max_fixed=0)
cells=[(mpf(i)/32,mpf(i+1)/32) for i in range(256)]+[(8+mpf(i)/16,8+mpf(i+1)/16) for i in range(224)]
f=open('table.txt','w'); f.write('%d %d\n'%(len(cells),N)); half=I(1)/2; wr=0
pp={}
for a,b in cells:
    for x in (a,b):
        if x not in pp: pp[x]=psi_pt(x)
    c=(a+b)/2; h=(b-a)/2; pc=psi_pt(c)
    G,ps=coeffs(I(c),half+pc,half-pc,iv.exp(-I(c)**2/2)/R2P,N)
    S=I([a,b]); A,B=pp[a],pp[b]; PH=I([(half+A).a,(half+B).b]); QQ=I([(half-B).a,(half-A).b]); ph=I([(iv.exp(-I(b)**2/2)/R2P).a,(iv.exp(-I(a)**2/2)/R2P).b])
    GN,pN=coeffs(S,PH,QQ,ph,N)
    G[N]=GN[N]; ps[N]=pN[N]; T=I([-h,h]); wr=max(wr,mpf((GN[N]*T**N).b))
    def dd(C):
        s=I(0)
        for j in range(N,1,-1): s=s*T+j*(j-1)*C[j]
        return s
    f.write('%s %s\n'%(nstr(c,20),nstr(h,20)))
    for C in (G,ps):
        for x in C: f.write(out(x)+'\n')
        f.write(out(dd(C))+'\n')
print('cells',len(cells),'largest remainder of G',nstr(wr,5))
