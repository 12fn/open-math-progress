from sdp import *
def thr(s,b,dV,lo,hi,n=9,tol=2e-6,loc=False):
    for _ in range(n):
        r=(lo+hi)/2;u=solve(s,r,b,dV,[Wp(s,r,b)] if loc else [],sharp=False)
        if u[0] is not None and u[0]<1+tol: lo=r
        else: hi=r
    return lo
if __name__=="__main__":
    for s,b in ((10,8/3),(10,1),(5,1),(5,8/3),(16,4),(3,1),(4,2),(30,8/3),(2,8/3),(10,8),(1.5,1),(2,.2)):
        rH=s*(s+b+3)/(s-b-1) if s>b+1 else None
        print(s,round(b,3),"rH",rH,"deg4 thr",round(thr(s,b,4,1.0,400,14),2),"deg4W",round(thr(s,b,4,1.0,400,14,loc=True),2),flush=True)
