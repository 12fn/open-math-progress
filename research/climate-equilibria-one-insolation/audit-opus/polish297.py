import json,sys
from multiprocessing import Pool
from hp import *
def job(a):
    T0,Tp,l,o,res=match(a[0],a[1],297)
    w,u=means(l,o); edges=sorted([cos(t) for t,_ in l[2]]+[cos(t) for t,_ in o[2]])
    amp=max([abs(ev(a_,h*i/40)[0]+1) for t,h,a_,_ in l[3] for i in range(41)])
    return [str(T0),str(Tp),[str(x) for x in edges],len(l[2]),len(o[2]),float(res),float(w),float(u),signs(l,o),float(min([abs(d) for _,d in l[2]+o[2]],default=mpf(0))),float(amp)]
if __name__=='__main__':
    seeds=json.load(open('seeds297.json'))
    with Pool(4) as p: R=p.map(job,seeds,chunksize=1)
    json.dump(R,open('polished297.json','w'),indent=0)
    prof=[l.split() for l in open('../profiles.txt')]; tab=[l.split() for l in open('../temperatures.txt') if l[0].isdigit()]
    used=set()
    for r in R:
        best=min(range(48),key=lambda i:abs(mpf(prof[i][0])-mpf(r[0]))); p=prof[best]
        ed=[mpf(x) for x in p[1:]]
        mt=abs(mpf(p[0])-mpf(r[0]))<1e-6 and len(ed)==len(r[2])
        de=max([abs(a-mpf(b)) for a,b in zip(ed,r[2])],default=0) if mt else None
        if mt: used.add(best)
        print(f"T_eq {float(mpf(r[0])):16.10f} T_pole {float(mpf(r[1])):12.6f} land/sea {r[3]:2d}/{r[4]} match-residual {r[5]:.1e} signs {r[8]} areamean {r[6]:10.5f} thetamean {r[7]:10.5f} min|slope| {r[9]:.2e} max|T+1| land {r[10]:.5f} :: "+(f"claimed row {best+1}, edge err {float(de):.1e}, mean diff {abs(float(tab[best][3])-r[6]):.1e}" if mt else "NOT IN CLAIMED LIST"))
    print('claimed rows reproduced:',len(used),'of 48; missing',sorted(set(range(48))-used))
