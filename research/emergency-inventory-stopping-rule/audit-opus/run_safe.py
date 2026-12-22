from exact import *; from safe_rule import *; import sys
def lb(p,R): return max((lower(p,R,L) for L in (R+4,R+8,R+12,R+16,R+22,R+30,R+40)),default=None)
def go(name,p,Smax,L):
    print('==',name); best=None; arg=None
    for S in range(1,Smax):
        g,s,(t,T)=F_exact(p,S,L)
        if best is None or g<best: best,arg=g,(s,S,t,T)
        l=lb(p,S+1); print(f'  S={S} F={float(g):.6f} {(s,t,T)}  g(S+1)>={float(l):.6f}')
        if l>=best: print(f'  SAFE STOP after {S}: global minimum {float(best):.9f} = {best if len(str(best))<90 else "..."} at {arg}  (exact proof)',flush=True); return
if __name__=='__main__':
    go('claimed instance',q(1,'0.1','0.1',1,50,4,29,1,8),30,23)
    for rat,r in [(3,'0.5'),(3,'0.8'),(3,'1'),(5,'0.25'),(5,'0.5'),(5,'0.8'),(5,'1')]:
        go(f'Table 7 Ke/Ko={rat} 1/nu=1 mu/nu={r}',q(5,r,1,1,100,10,10*rat,5,5),45,60)
