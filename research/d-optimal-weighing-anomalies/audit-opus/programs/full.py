import numpy as np, sys
from pent import dense
def paley(q):
    sq=np.zeros(q,int)-1; sq[[x*x%q for x in range(1,q)]]=1; sq[0]=0
    i=np.arange(q);C=sq[(i[:,None]-i[None,:])%q]
    H=np.ones((q+1,q+1),int);H[1:,1:]=C-np.eye(q,dtype=int);return H
def gf27():
    # F3[x]/(x^3-x-1)... = x^3+2x+2
    E=[(a,b,c) for a in range(3) for b in range(3) for c in range(3)]
    def mul(u,v):
        r=[0]*5
        for i in range(3):
            for j in range(3): r[i+j]+=u[i]*v[j]
        for k in (4,3): r[k-2]+=r[k];r[k-3]+=r[k]   # x^3=x+1
        return tuple(x%3 for x in r[:3])
    sq={mul(e,e) for e in E if e!=(0,0,0)};assert len(sq)==13 and (0,0,0) not in sq
    H=np.ones((28,28),int)
    for i,x in enumerate(E):
        for j,y in enumerate(E):
            d=tuple((a-b)%3 for a,b in zip(x,y)); H[i+1,j+1]=(0 if d==(0,0,0) else 1 if d in sq else -1)-(i==j)
    return H
def syl(n):
    H=np.ones((1,1),int)
    while len(H)<n:H=np.block([[H,H],[H,-H]])
    return H
def norm(H):H=H*H[0];return H   # first row ones
def isH(H):assert (H.T@H==len(H)*np.eye(len(H),dtype=int)).all();return H
def seed():
    b=np.array([1]*5+[-1]*5);R=[b,b];E=(2,3);L=(1,4)
    for S,T,a in [(E,L,0),(E,L,0),(L,E,2),(L,E,-2),(L,L,0)]:
        for i in range(5):
            r=-np.ones(10,int); r[[(i+s)%5 for s in S]]=1; r[5:]=1; r[[5+(i+a+s)%5 for s in T]]=-1; R.append(r)
    R=np.array(R);assert (R.sum(1)==0).all() and R.shape==(27,10);return R
def partI(h):
    Q=isH(gf27())[:,:10];R=syl(h)[1:]
    return np.vstack([np.repeat(seed(),h,axis=1),np.kron(Q,R)])
def target(N,t,d,AF):
    b=np.array([1]*(N//2)+[-1]*(N//2));Z=np.zeros_like(AF)
    return (N*t+4*d)*np.eye(N,dtype=int)-t+np.outer(b,b)-4*np.block([[AF,Z],[Z,AF]])
def binary(Y):
    Y=Y*Y[:,:1];return (Y[:,1:]<0).astype(int)
def matching(h):
    v=5*h; s=1;t=3
    H5=isH(np.kron(syl(h//4),isH(paley(19)))) ; H5=norm(H5)[1:]
    W=isH(paley(v*s+3))[:,:v]
    AF=dense(h).astype(int);cl=np.arange(v)//h
    M=AF*((((cl[:,None]-cl[None,:])%5==2)|((cl[:,None]-cl[None,:])%5==3)).astype(int));assert (M.sum(0)==1).all()
    mate=M.argmax(0);pairs=[(x,mate[x]) for x in range(v) if x<mate[x]];pairs+=[(x+v,y+v) for x,y in pairs];assert len(pairs)==v
    N=2*v;Y1=np.zeros((len(H5),N),int);Y2=np.zeros((len(W),N),int)
    for k,(x,y) in enumerate(pairs): Y1[:,x]=Y1[:,y]=H5[:,k];Y2[:,x]=W[:,k];Y2[:,y]=-W[:,k]
    Y=np.vstack([partI(h),Y1,Y2]);d=2*h+1
    assert set(np.unique(Y))=={-1,1} and (Y.sum(1)==0).all()
    n=N-1;r=4*d+1;assert Y.shape==(n*t+r,N),(Y.shape,n*t+r)
    assert (Y.T@Y==target(N,t,d,AF)).all()
    X=binary(Y);assert X.shape==(n*t+r,n)
    Gm=(X.T@X).astype(float);sg,ld=np.linalg.slogdet(Gm)
    z=v//2*t+d;ev=np.linalg.eigvalsh(AF.astype(float))
    pred=np.log(4*(t+1)/t**2)+2*np.log(z-ev).sum()
    upP=np.log(4*(t+1)/t**2)+2*(v*np.log(z)-v*d/2/z**2+np.log1p(-d*d/z**2)+d*d/z**2)
    print('matching h',h,'n',n,'m',X.shape[0],'t',t,'r',r,'logdet',ld,'formula',pred,'upper bound logP',upP,'margin',ld-upP,flush=True)
def clique(H,q,orders):
    h=H*q;N=10*h;t=2;c=q-1;d=2*h+c
    Y=np.repeat(partI(H),q,axis=1)
    Q=np.vstack([isH(o)[:,:10*H] for o in orders]);assert len(Q)==28*H+4
    Y=np.vstack([Y,np.kron(Q,syl(q)[1:])])
    C5=np.array([[int((i-j)%5 in(1,4)) for i in range(5)] for j in range(5)])
    AF=np.kron(C5,np.ones((h,h),int))+np.kron(np.eye(5*H,dtype=int),1-np.eye(q,dtype=int))
    r=4*d+1;print('clique',H,q,'shape',Y.shape,'nt+r',(N-1)*t+r,'r<n',r<N-1,'gram ok',(Y.T@Y==target(N,t,d,AF)).all())
clique(1,4,[syl(32)]); clique(4,4,[paley(43),paley(71)]); clique(4,8,[paley(43),paley(71)])
matching(128)
matching(256)
from sympy import isprime
print(isprime(164023),isprime(294731),164024+294732-28*16384, [isprime(q) for q in (71,103,43,59,19,11)])
