"""Locate Q_* independently: pole shooting, one sea crossing, hit T(c)=-1 and dT/dtheta(c)=0.
Then at that single Q find matched profiles with m land crossings for several m, both equator signs."""
from hp import *
from multiprocessing import Pool
Tp,Q=mpf('-39.15'),mpf('297.4'); e=mpf(10)**-20
for _ in range(9):
    o=ocean(Tp,Q); a=ocean(Tp+e,Q); b=ocean(Tp,Q+e); F=matrix([o[0]+1,o[1]])
    J=matrix([[(a[0]-o[0])/e,(b[0]-o[0])/e],[(a[1]-o[1])/e,(b[1]-o[1])/e]]); d=lu_solve(J,-F); Tp+=d[0]; Q+=d[1]
o=ocean(Tp,Q); QS,TS=Q,Tp
Tp_y=J[1,0]/J[0,0]
def coast(z):           # residual flux mismatch after matching temperature: land flux - ocean flux
    l=land(-1+z,QS); y=l[0]+1; t=TS+y/J[0,0]
    for _ in range(6):
        q=ocean(t,QS); q2=ocean(t+e,QS); t-=(q[0]-l[0])/((q2[0]-q[0])/e)
    q=ocean(t,QS); return l[1]-q[1],len(l[2]),t,l,q
def find(am):
    sg,m=am
    # bracket: land(delta) must have exactly m crossings; scan u=1/sqrt(delta)
    f=lambda u:coast(sg/u**2)
    u0=mpf(m)/mpf('1.5'); step=mpf('0.08'); prev=None; u=u0-mpf('0.4')
    if u<1: u=mpf(1)
    while u<u0+0.8:
        r=f(u)
        if prev and prev[1][0]*r[0]<0 and m in (prev[1][1],r[1]):
            lo,hi=prev[0],u; flo=prev[1][0]
            fl,fh=prev[1][0],r[0]
            for _ in range(25):
                mid=(lo*fh-hi*fl)/(fh-fl) if _%3 else (lo+hi)/2; g=f(mid)
                if g[0]*fl>0: lo,fl=mid,g[0]
                else: hi,fh=mid,g[0]
                if abs(g[0])<mpf(10)**-18: break
            if g[1]==m: 
                return sg,m,mid,g[0],len(g[4][2]),g[3][0],signs(g[3],g[4])
        prev=(u,r); u+=step
    return sg,m,None
if __name__=='__main__':
    print('Q_* =',mp.nstr(QS,25),' T_pole =',mp.nstr(TS,20),' ocean edge r_* =',mp.nstr(cos(o[2][0][0]),20),' sea crossings',len(o[2]),' residuals',mp.nstr(o[0]+1,3),mp.nstr(o[1],3))
    f=lambda x:(203-B)/(QS*(s0+s1*(1-x*x)))
    print('co-albedo needed to hold T=-1 on all land: from',mp.nstr(f(mpf(0)),6),'to',mp.nstr(f(cos(TC)),6),'(inside [0.4,0.7])')
    with Pool(4) as p:
        for r in p.imap(find,[(s,m) for m in (20,30,40) for s in(1,-1)]):
            if r[2] is None: print(r); continue
            sg,m,u,g,ns,Tc,ok=r
            print(f"equator {'warm' if sg>0 else 'icy '} m={m:3d} sea {ns}: |T_eq+1|={mp.nstr(1/u**2,12)}  m^2*delta={mp.nstr(m*m/u**2,8)}  flux mismatch {mp.nstr(g,2)}  T(coast)+1={mp.nstr(Tc+1,4)} signs {ok}",flush=True)
