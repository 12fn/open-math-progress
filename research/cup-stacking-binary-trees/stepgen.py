# Sanity test of the Step Theorem: build mix certificates for h > 2*V+7 EXACTLY by the recipe in its proof
# (nominal weights theta0 + 2-parameter correction on the 2^-N grid, linear pairing rule R, rounding by at most 2),
# then verify them with checker.check_mix and check the "good state" conclusion.  Not part of the proof.
import sys, json, glob
from fractions import Fraction as Fr
from ortools.sat.python import cp_model
import checker
D=json.load(open('asym.json')); eps=Fr(D['eps']); V=D['V']; N=D['N']
def good_states(lo,hi,extra):
    best={}
    for f in glob.glob('mixc/mix_h*.json'):
        hh=int(f.split('mix_h')[1].split('_')[0])
        if lo<=hh<=hi:
            c=json.load(open(f)); vec=tuple(int(z) for z in c['vec']); tot=sum(vec)
            dev=max(abs(Fr(x,tot)-Fr(1,4)) for x in vec)
            if dev<=eps and 4*c['top']<=hh+16 and (hh not in best or dev<best[hh][2]): best[hh]=(c['top'],vec,dev)
    for hh,v in extra.items():
        if lo<=hh<=hi: best[hh]=v
    return best
def step(h,G_):
    r=h%4; c=D['cases'][str(r)]; par,d,m=c['par'],c['d'],c['m']
    th0=[Fr(t,16) for t in c['theta16']]; u=c['u']; w=c['w']; R=[[Fr(x) for x in row] for row in c['R']]
    v0=(h-d)//2; assert v0%2==par and h==2*v0+d
    E=[(s,s+s2-d,s2,j) for s in range(m) for s2 in range(m) for j in range(4) if 0<=s+s2-d<=3 and (j-par-s)%2==0]
    nE=len(E)
    st=[G_[v0+s] for s in range(m)]
    l=max(s_[0] for s_ in st)
    Nc=[[x<<(l-s_[0]) for x in s_[1]] for s_ in st]
    g=[]
    for s in range(m):
        tot=sum(Nc[s]); f=[Fr(x,tot) for x in Nc[s]]; jbar=sum(q*f[q] for q in range(4))
        g.append([f[q]*v0/(v0+s-jbar) for q in range(4)])
    B=[[1 if E[k][3]==j else 0 for k in range(nE)] for j in range(4)]
    BR=[[sum(B[j][k]*R[k][b] for k in range(nE)) for b in range(4*m+1)] for j in range(4)]
    Dm=[[[BR[j][4*cc+q]+BR[j][4*m]/8-Fr(1,8) for q in range(4)] for cc in range(m)] for j in range(4)]
    Ec=[[sum(Dm[j][cc][q]*g[cc][q] for q in range(4)) for j in (2,3)] for cc in range(m)]
    e0=[sum(th0[cc]*Ec[cc][k] for cc in range(m)) for k in range(2)]
    Mx=[[sum(u[cc]*Ec[cc][k] for cc in range(m)),sum(w[cc]*Ec[cc][k] for cc in range(m))] for k in range(2)]
    det=Mx[0][0]*Mx[1][1]-Mx[0][1]*Mx[1][0]
    al=(-e0[0]*Mx[1][1]+e0[1]*Mx[0][1])/det; be=(-e0[1]*Mx[0][0]+e0[0]*Mx[1][0])/det
    grid=Fr(1,2**(N-1))
    rnd=lambda z: round(z/grid)*grid
    al,be=rnd(al),rnd(be)
    th=[th0[cc]+al*u[cc]+be*w[cc] for cc in range(m)]
    t=[th[cc]*2**N for cc in range(m)]
    assert all(x.denominator==1 and x>0 and x%2==0 for x in t) and sum(t)==2**N
    t=[int(x) for x in t]
    Yh=[th[cc]*g[cc][q] for cc in range(m) for q in range(4)]; beta=sum(Yh)/8
    xh=[sum(R[e][b]*Yh[b] for b in range(4*m))+R[e][4*m]*beta for e in range(nE)]
    assert all(x>=0 for x in xh), "pairing rule negative"
    M_=15*2**(l-3); G=Fr(M_*2**N,v0)
    Y=[[t[cc]*Nc[cc][q] for q in range(4)] for cc in range(m)]
    assert all(G*Yh[4*cc+q]==Y[cc][q] for cc in range(m) for q in range(4))
    x0=[G*x for x in xh]
    q2=[2*int(x//2) for x in x0]
    mdl=cp_model.CpModel(); z=[mdl.NewIntVar(0,2,'') for _ in E]
    for cc in range(m):
        for q in range(4):
            lhs=sum(z[k]*((E[k][0]==cc and E[k][1]==q)+(E[k][2]==cc and E[k][3]==q)) for k in range(nE))
            rhs=Y[cc][q]-sum(q2[k]*((E[k][0]==cc and E[k][1]==q)+(E[k][2]==cc and E[k][3]==q)) for k in range(nE))
            mdl.Add(lhs==rhs)
    sv=cp_model.CpSolver(); sv.parameters.num_workers=2
    assert sv.Solve(mdl) in (cp_model.OPTIMAL,cp_model.FEASIBLE), "rounding failed"
    x=[q2[k]+sv.Value(z[k]) for k in range(nE)]
    assert all(abs(x[k]-x0[k])<=2 for k in range(nE))
    used=[(E[k],x[k]) for k in range(nE) if x[k]]
    top=max((v0+e[0]+e[3])//2 for e,_ in used); L0=l+N
    out=[sum(xv for e,xv in used if e[3]==j)<<(top-L0) for j in range(4)]
    cert={'h':h,'v0':v0,'d':d,'lev':l,'N':N,'top':top,'classes':[[s,st[s][0],[str(q) for q in st[s][1]],t[s]] for s in range(m)],
          'pairs':[[e[0],e[1],e[2],e[3],str(xv)] for e,xv in used],'vec':[str(o) for o in out]}
    states={(v0+s,st[s][0],tuple(st[s][1])) for s in range(m)}
    key=checker.check_mix(cert,states)
    tot=sum(out); dev=max(abs(Fr(o,tot)-Fr(1,4)) for o in out)
    assert dev<=eps and 4*top<=h+16, (float(dev),top)
    return (top,tuple(out),dev),float(min(xh)),float(dev),max(abs(th[cc]-th0[cc]) for cc in range(m))
if __name__=="__main__":
    H0,H1=int(sys.argv[1]),int(sys.argv[2])
    G_=good_states(H0//2-5,H1//2+8,{})
    worst=(1,0,0)
    for h in range(H0,H1+1):
        stt,mn,dev,dth=step(h,G_)
        G_[h]=stt
        worst=(min(worst[0],mn),max(worst[1],dev),max(worst[2],float(dth)))
        if (h-H0)%50==0: print(h,'ok: min pairing value %.5f, deviation %.2e, |theta-theta0| %.2e'%(mn,dev,float(dth)),flush=True)
    print('ALL OK for h in',H0,H1,': min pairing value %.5f, max deviation %.2e, max |theta-theta0| %.2e'%worst)
