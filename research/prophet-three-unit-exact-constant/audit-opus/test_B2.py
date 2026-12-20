import random, math
from multiprocessing import Pool
from search_lb import V_of, P_of, RHO
N=300
def build(t):
    kj,qj,Jw,lx,ly,A,B=t
    return [[(B,1.0)]]*3+[[(A,ly/N)]]*N+[[(1.0,lx/N)]]*N+[[(Jw,qj)]]*kj
def rat(t):
    kj,qj,Jw,lx,ly,A,B=t
    if not(0<B<=A<=1<=Jw and 0<qj<=1 and lx>0 and ly>0 and lx<N and ly<N): return 9
    I=build(t); return V_of(I)/P_of(I)
def run(seed):
    rnd=random.Random(seed)
    t=[rnd.randint(1,4),rnd.uniform(0.01,0.9),rnd.uniform(1,100),rnd.uniform(0.5,2),rnd.uniform(0.5,2),0.68,0.5]
    cur=rat(t); s=1.0
    for it in range(2500):
        u=list(t)
        if rnd.random()<0.1: u[0]=max(1,u[0]+rnd.choice([-1,1]))
        for i in range(1,7): u[i]=u[i]*math.exp(rnd.gauss(0,0.05*s))
        r=rat(u)
        if r<cur: cur,t=r,u
        else: s=max(0.05,s*0.999)
    return cur,t
if __name__=='__main__':
    with Pool(4) as p: res=sorted(p.map(run,range(16)))
    for r,t in res[:4]: print(round(r,9),[round(x,4) for x in t])
    base=rat([1,1e-5,1e5,1.1506,1.3465,1-math.exp(-1.1506),1-math.exp(-1.1506)-1.1506*math.exp(-2.4971)])
    print('2-block tie-priced reference at N=300, J=1e5:',base,' below rho any?',res[0][0]<RHO)
