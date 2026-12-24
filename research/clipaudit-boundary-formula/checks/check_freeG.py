"""Program B for the fair-walk table of formula G (floor -14.5 sqrt t): bracket test for freeG_table.txt, writes freeGB.txt. usage: check_freeG.py NPROC"""
import sys
from multiprocessing import Pool
import check_free
from check_free import free,H
from files import data,out,num
check_free.FLB=14.5
if __name__=='__main__':
    A={}
    for l in data('freeG_table.txt'): n,p,h,_=l.split(); A[int(n),int(p)]=num(h)
    ps=sorted({p for _,p in A}); assert len(A)==len(ps)*len(H)
    with Pool(int(sys.argv[1])) as P: B=dict(zip(ps,P.map(free,ps,chunksize=1)))
    with open(out('freeGB.txt'),'w') as f:
        for p in ps: f.write('%d %s\n'%(p,' '.join(x[1].hex() for x in B[p])))
    # A gives up mass below -14 sqrt t: at most P(reach 14 sqrt t by T0)<=(3.5 ln T0+1)e^{1/2-98}<1e-40
    bad=[(h,p) for p in ps for i,h in enumerate(H) if not B[p][i][0]<=A[h,p]<=B[p][i][1]+1e-40]
    print('largest relative A/B',max(A[h,p]/B[p][i][1]-1 for p in ps for i,h in enumerate(H)),'bad',bad); assert not bad; print('ALL OK')
