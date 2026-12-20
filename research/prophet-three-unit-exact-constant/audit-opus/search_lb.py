# Adversarial numeric search for instances with V/P below rho (would refute the lower bound).
import random, math, sys
from multiprocessing import Pool
RHO=0.685235373087373
def V_of(inst):  # inst: list of offers, each list of (value,prob); arrival order
    W=[0.0]*4
    for off in reversed(inst):
        rest=1-sum(p for _,p in off)
        new=[0.0]*4
        for r in range(1,4):
            e=rest*W[r]
            for x,p in off: e+=p*max(W[r],x+W[r-1])
            new[r]=e
        W=new
    return W[3]
def P_of(inst):
    levels=sorted({x for off in inst for x,_ in off if x>0})
    tot=0.0; prev=0.0
    for y in levels:
        # E min(3,N(y)), N(y)=#offers with value>=y
        pm=[1.0,0,0,0]
        for off in inst:
            q=sum(p for x,p in off if x>=y)
            if q==0: continue
            pm=[pm[0]*(1-q), pm[1]*(1-q)+pm[0]*q, pm[2]*(1-q)+pm[1]*q, pm[3]+pm[2]*q]
        tot+=(y-prev)*(pm[1]+2*pm[2]+3*pm[3]); prev=y
    return tot
def ratio(inst):
    P=P_of(inst); return V_of(inst)/P if P>0 else 9
def block_inst(params,N):
    # params: list of (price, intensity) blocks in arrival order, plus sure count 3 at first price, plus jackpot
    inst=[]
    for k,(w,lam) in enumerate(params):
        w=abs(w); lam=abs(lam)
        if k==0: inst+= [[(w,1.0)]]*3
        else:
            p=min(lam/N,1.0); inst+=[[(w,p)]]*N
    inst.append([(1e4,1e-4)])
    return inst
def climb(seed):
    rnd=random.Random(seed)
    K=rnd.choice([3,4,5,6]); N=150
    params=[(rnd.uniform(0.2,1.5),rnd.uniform(0.1,3)) for _ in range(K)]
    if rnd.random()<0.5: params.sort()  # increasing price
    cur=ratio(block_inst(params,N)); step=0.3
    for it in range(1500):
        cand=[(w*math.exp(rnd.gauss(0,step)),l*math.exp(rnd.gauss(0,step))) for w,l in params]
        if rnd.random()<0.2:
            i,j=rnd.sample(range(1,K),2) if K>2 else (1,1); cand[i],cand[j]=cand[j],cand[i]
        r=ratio(block_inst(cand,N))
        if r<cur: cur,params=r,cand
        else: step=max(step*0.997,0.01)
    return cur,K,params
def rand_small(seed):
    rnd=random.Random(seed); best=9
    for _ in range(3000):
        n=rnd.randint(1,7); inst=[]
        for _ in range(n):
            s=rnd.randint(1,3); ps=[rnd.random() for _ in range(s)]; tot=sum(ps)+rnd.random()
            inst.append([(math.exp(rnd.uniform(-3,3)),p/tot) for p in ps])
        best=min(best,ratio(inst))
    return best
if __name__=='__main__':
    with Pool(4) as pool:
        sm=pool.map(rand_small,range(8))
        print('random small general instances: min ratio',min(sm))
        res=pool.map(climb,range(24))
    res.sort(key=lambda t:t[0])
    for r,K,p in res[:6]: print(f'{r:.9f} K={K}',[(round(abs(w),4),round(abs(l),4)) for w,l in p])
    print('any below rho?', any(r<RHO for r,_,_ in res+[(s,0,0) for s in sm]))
