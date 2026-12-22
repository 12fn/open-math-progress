# Referee's own Example 2 check: Taylor series point arithmetic, 50 digits; forward sensitivities; plus one switch path-mass checks
from mpmath import mp,mpf,exp,findroot
mp.dps=40
r=(mpf('.01'),mpf('.02'));K=mpf(100);g=mpf('.8');al=(mpf('.5'),mpf(3));be=(mpf('.001'),mpf('.002'))
def piece(y,D,dDs,h,ell,steps,ORD=22):
    # y = n1,n2, then pairs of sensitivities w.r.t. D1, D2
    a=D/ell; hs=h/steps
    for q in range(steps):
        s0=hs*q
        c=[[v] for v in y]
        A=[al[i]*a+2*be[i]*a*a*s0 for i in(0,1)];B=[2*be[i]*a*a for i in(0,1)]
        dA=[(al[i]+4*be[i]*a*s0)/ell for i in(0,1)];dB=[4*be[i]*a/ell for i in(0,1)]
        for k in range(ORD):
            new=[]
            S=[c[0][j]+c[1][j] for j in range(k+1)]
            for i in(0,1):
                v=(r[i]-g-A[i])*c[i][k]+g*c[1-i][k]-r[i]/K*sum(c[i][j]*S[k-j] for j in range(k+1))
                if k:v-=B[i]*c[i][k-1]
                new.append(v/(k+1))
            for w in(0,1):
                b=2+2*w;dS=[c[b][j]+c[b+1][j] for j in range(k+1)]
                for i in(0,1):
                    v=(r[i]-g-A[i])*c[b+i][k]+g*c[b+1-i][k]-r[i]/K*sum(c[b+i][j]*S[k-j]+c[i][j]*dS[k-j] for j in range(k+1))-dDs[w]*dA[i]*c[i][k]
                    if k:v-=B[i]*c[b+i][k-1]+dDs[w]*dB[i]*c[i][k-1]
                    new.append(v/(k+1))
            for z in range(6):c[z].append(new[z])
        y=[sum(c[z][k]*hs**k for k in range(ORD+1)) for z in range(6)]
    return y
H=mpf(1)/2
def E(x,y):
    s=[mpf(1),mpf(1)]+[mpf(0)]*4
    s=piece(s,x,(1,0),H,H,6);s=piece(s,mpf(0),(0,0),H,H,4);s=piece(s,y,(0,1),H,H,6)
    return s[0]+s[1],s[2]+s[3],s[4]+s[5]
if __name__=='__main__':
    for x in('0','.4998720','.4998721','.5','1'):
        e=E(mpf(x),1-mpf(x));print(x,mp.nstr(e[0],14),mp.nstr(e[1],12),mp.nstr(e[2],12),mp.nstr(e[1]-e[2],8))
    print('root',findroot(lambda x:(lambda e:e[1]-e[2])(E(x,1-x)),(mpf('.4998'),mpf('.4999')),tol=1e-25))
    v=[E(mpf(i)/20,1-mpf(i)/20) for i in range(21)];G=[a[1]-a[2] for a in v]
    print('min slope of G prime',mp.nstr(min((G[i+1]-G[i])*20 for i in range(20)),8))
