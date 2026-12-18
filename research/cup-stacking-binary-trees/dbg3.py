import sys, json, glob, os
os.environ['MAXM']='6'
import mixgen as M
from ortools.sat.python import cp_model
h=int(sys.argv[1]); d=int(sys.argv[2]); N=int(sys.argv[3])
S={}
for f in glob.glob('mixc/mix_h*.json'):
    hh=int(f.split('mix_h')[1].split('_')[0])
    if h//2-10<=hh<=h//2+10:
        c=json.load(open(f)); S.setdefault(c['h'],[]).append((c['top'],tuple(int(z) for z in c['vec']),f))
v0=(h-d)//2; lcap=-(-v0//2)-N
comps=[];info=[]
for s in range(M.MAXM):
    for stt in [q for q in S.get(v0+s,[]) if q[0]<=lcap][:1]:
        comps.append(s); info.append(stt)
print('comps',comps,[(st[0],[round(x/sum(st[1]),4) for x in st[1]]) for st in info])
l=max(st[0] for st in info)
y=[[c<<(l-st[0]) for c in st[1]] for st in info]
ref=sum(y[0]); yhat=[[c/ref for c in yc] for yc in y]
E=[e for e in M.edge_list(v0,d,comps) if e[4]>=l+N+1]
r=M.lp(E,len(comps),yhat)
print('free',r[0],[round(t*2**N,2) for t in r[1]])
tt=M.round_grid(r[1],N)[0]; print('tt',tt)
act=[c for c in range(len(comps)) if tt[c]]
remap={c:a for a,c in enumerate(act)}
Ea=[(remap[e[0]],e[1],remap[e[2]],e[3],e[4]) for e in E if e[0] in remap and e[2] in remap]
Y=[[tt[c]*q for q in y[c]] for c in act]
tot=sum(sum(q) for q in Y)
r2=M.lp(Ea,len(act),[[q/tot for q in Yc] for Yc in Y],tau_fixed=[1.0]*len(act)); print('fixed lp',r2[0] if r2 else None)
print('parities',[[q%2 for q in Yc] for Yc in Y],'bits',tot.bit_length())
print('int_solve with devlp:',M.int_solve(Ea,Y,devlp=r2[0]) is not None)
print('int_solve plain:',M.int_solve(Ea,Y) is not None)
