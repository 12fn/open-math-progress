"""Section F of proof.md: the inequality (F.2) step by step, as an equality with the terms J1 to J4 written out and
the remainder e(t) in closed form, U<=0, and the speed exponent 2j/(Ga+2j) of CONJECTURES.md, item 4.
Steps parallel paths from the definition. usage: check_F.py seed"""
import sys, math, random
if not __debug__: sys.exit("refuses to run under -O")
def run(ks,eps,al,f0,b0,T,p0,track):
    # path i: list of pheromone; flows stored per edge step
    P=[[p0[i]]*k for i,k in enumerate(ks)]; F=[[0.]*(k+1) for k in ks]; B=[[0.]*(k+1) for k in ks]; H=[]
    for t in range(T):
        f,b=f0+al*t,b0+al*t; o=sum(q[0] for q in P); i_=sum(q[-1] for q in P); as_=ad=0.
        a=P[0][0]/o; c=P[0][-1]/i_; p1,pk=P[0][0],P[0][-1]
        for i,k in enumerate(ks):
            F[i][0]=f*P[i][0]/o; B[i][k]=b*P[i][-1]/i_
            nF=[0.]+F[i][:k]; nB=B[i][1:]+[0.]          # everybody at an interior vertex goes on
            as_+=B[i][1]; ad+=F[i][k-1]
            for e in range(k): P[i][e]=(1-eps)*P[i][e]+eps*(F[i][e]+B[i][e+1])
            F[i]=nF; B[i]=nB
        if track(t): H.append((t,a,c,p1,pk,o,i_,as_,ad,f,b))
    return H
R=random.Random(int(sys.argv[1])); worst=0; n=0; gap=0.
for _ in range(60):
    k=R.randint(1,5); ks=[k]+[k+R.randint(1,5) for _ in range(R.randint(1,3))]; eps=R.uniform(.1,.95); al=math.exp(R.uniform(-2,2)); f0,b0=R.uniform(0,3),R.uniform(0,3)
    H=run(ks,eps,al,f0,b0,3000,[math.exp(R.uniform(-3,3)) for _ in ks],lambda t:True)
    of=lambda t:2*al*t+f0+b0-al*(k-1)-2*al/eps
    def U(t):
        w=eps*(b0+al*(t-k+1))/of(t+1); wt=eps*(f0+al*(t-k+1))/of(t+1); h=H[t]
        x1=math.log(h[3]/of(t))-h[5]/of(t); x2=math.log(h[4]/of(t))-h[6]/of(t); assert x1<=-1 and x2<=-1
        return x1/w+x2/wt+sum(math.log(H[t-i][1])+math.log(H[t-i][2]) for i in range(1,k))
    t0=int(20/eps)+20
    for t in range(t0,2990):
        h=H[t]; Es=1-h[7]/(b0+al*(t-k+1)); Ed=1-h[8]/(f0+al*(t-k+1))
        q=eps/of(t+1); fd,bd=f0+al*(t-k+1),b0+al*(t-k+1); J=0.
        for f,z,sh,shd,p,tot in ((h[9],bd,h[1],H[t-k+1][2],3,5),(h[10],fd,h[2],H[t-k+1][1],4,6)):    # J1, J2 at s and J3, J4 at d
            X=h[tot]/of(t); gr=(H[t+1][p]/of(t+1))/(h[p]/of(t)); w1,w2=q*f,q*z
            Ja=math.log(gr)+w1*math.log(X)-w2*math.log(shd/(sh*X)); Jb=(w1+w2)*(X-1-math.log(X)); assert Ja>-1e-12 and Jb>=0; J+=(Ja+Jb)/w2
        u,v=U(t),U(t+1); e=v-u-Es-Ed-J          # the remainder e(t) of (F.2)
        o1,o2=of(t+1),of(t+2); h=H[t+1]; x1=math.log(h[3]/o1)-h[5]/o1; x2=math.log(h[4]/o1)-h[6]/o1     # and the same from step 3 of the proof
        ex=(x1*(o2/(bd+al)-o1/bd)+x2*(o2/(fd+al)-o1/fd))/eps; assert abs(e-ex)<1e-9*(1+abs(v)),(t,e,ex); gap=max(gap,abs(e-ex)/(1+abs(v)))
        worst=max(worst,(abs(e)-1e-11*abs(v))*t*t/abs(v)); n+=1
print("steps",n,"largest C needed in (F.2): %.3f, equality holds up to %.1e"%(worst,gap)); assert worst<15
for k,j,dl in [(1,1,.1),(2,1,.1),(2,3,.2),(3,2,.5),(1,4,.5),(4,3,.05)]:
    eps=1-dl; T=2**19 if k+j<6 else 2**18; H=run([k,k+j],eps,1.,1.,2.,T,[1.,.02],lambda t:t in (T//16-1,T-1)); G=4/eps+2*(k-1)+2*j
    # exact ODE for small 1-a; measured local exponent
    e=-math.log((1-H[1][1])/(1-H[0][1]))/math.log(H[1][0]/H[0][0]); print("k",k,"extra",j,"delta",dl,"1-a %.3e -> %.3e"%(1-H[0][1],1-H[1][1]),"exponent %.4f predicted %.4f"%(e,2*j/G)); assert abs(e-2*j/G)<.003*e
print("ALL OK")
