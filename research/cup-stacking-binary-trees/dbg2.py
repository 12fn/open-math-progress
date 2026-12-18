import sys, json, glob, os
os.environ['MAXM']='6'
import mixgen as M
h=int(sys.argv[1])
S={}
for f in glob.glob('mixc/mix_h*.json'):
    hh=int(f.split('mix_h')[1].split('_')[0])
    if h//2-10<=hh<=h//2+10:
        c=json.load(open(f)); S.setdefault(c['h'],[]).append((c['top'],tuple(int(z) for z in c['vec']),f))
for v in sorted(S):
    st=S[v][0]; tot=sum(st[1]); print(v,st[0],[round(x/tot,5) for x in st[1]], 'lev bound',v/4+4)
orig=M.int_solve
def wrapped(E,Y,tl=5.0,devlp=None):
    r=orig(E,Y,tl,devlp)
    print('   int_solve ->',None if r is None else 'ok', 'ncomp',len(Y),'edges',len(E),'bits',sum(sum(y) for y in Y).bit_length())
    return r
M.int_solve=wrapped
origlp=M.lp
def wlp(E,nc,yhat,tau_fixed=None):
    r=origlp(E,nc,yhat,tau_fixed)
    if tau_fixed is None: print(' lp free: nc',nc,'edges',len(E),'->',None if r is None else round(r[0],6))
    return r
M.lp=wlp
c=M.try_mix(h,S,maxstates=1,Ns=(16,12,8,5,3,2),ntry=2,tol=1.5e-4)
print([(round(a,5),b,cc['N'],cc['d']) for a,b,cc in c])
