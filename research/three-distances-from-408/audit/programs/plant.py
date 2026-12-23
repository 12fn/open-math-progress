# plant errors in plans; my checker and (scratch copy of) the author's checker must both reject
import random,subprocess,sys,os
from planref import *
AUTH=sys.argv[1]; T=sys.argv[2]   # folder checks, temp folder
R=loadrows(); random.seed(408)
def show(L): return '\n'.join(' '.join(map(str,l)) for l in L)+'\n'
def base(n): return [l.split() for l in open(W+'plans/'+n).read().strip().split('\n')]
def cutsof(L,k): return [i for i,l in enumerate(L) if l[0]==k]
M={}
def m(f): M[f.__name__]=f; return f
@m
def change_state(L): i=random.choice(cutsof(L,'B')); L[i][1]=str((int(L[i][1])+1)%(int(L[0][1])**2))
@m
def swap_two_letters(L): i=random.choice(cutsof(L,'B')); L[i][3],L[i][6]=L[i][6],L[i][3]
@m
def swap_images(L):
    i,j=random.sample(cutsof(L,'B'),2); L[i][-1],L[j][-1]=L[j][-1],L[i][-1]
@m
def change_group_label(L):
    i=random.choice(cutsof(L,'G')); z=[x for x in range(int(L[0][1])) if str(x) not in L[i][2:8]]; L[i][random.choice([3,4,5,6,7])]=str(random.choice(z))
@m
def group_twice(L): g=cutsof(L,'G'); L[g[0]][1]=L[g[1]][1]
@m
def join_param(L): L[3][7]=str((int(L[3][7])+1)%int(L[0][1]))+'' ; L[3][4]=str((int(L[3][4])+1)%int(L[0][1]))
@m
def swap_directions(L): L[2][8],L[2][9]=L[2][9],L[2][8]
@m
def drop_switch(L):   # remove the first 12 cuts: (1) still holds, but one or two group circles are lost
    c=[l[:-1]+[str(int(l[-1])-12)] for l in L[16:] if l[0]!='END']; L[4:]=c+[['END']]
@m
def two_cycles(L):    # compose a whole switch by the identity: (1) still holds, connectivity must fail
    for i in range(12): L[4+i][-1]=str(i)
@m
def free_L0(L): i=random.choice(cutsof(L,'G')); z=[x for x in range(int(L[0][1])) if str(x) not in L[i][2:8]]; L[i][2]=str(z[0])   # L0 of a group cut: free unless used, may be accepted
for name in sys.argv[3:]:
    for k,f in M.items():
        L=base(name); f(L); t=show(L)
        mine=check(t,R); fn=T+'/x.txt'; open(fn,'w').write(t)
        try: r=subprocess.run([sys.executable,'check_plans.py',fn],cwd=AUTH,capture_output=True,text=True,timeout=40)
        except subprocess.TimeoutExpired: print(name,k,'| referee:',mine or 'ACCEPT','| author: HANGS (no answer in 40 s)',flush=True); continue
        print(name,k,'| referee:',mine or 'ACCEPT','| author:','ACCEPT' if r.returncode==0 else 'reject '+r.stderr.strip().split('\n')[-1][:60],flush=True)
