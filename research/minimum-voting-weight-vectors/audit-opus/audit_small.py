"""20-voter five-type game: free-weight ILP recount, types, and wt check. Plus random/deliberate mutations of the package checkers."""
import json, random, sys, pathlib, itertools
root=pathlib.Path(__file__).resolve().parent.parent
from audit_more import optima
from audit_family import ntypes
ks,ws,s,Q=(7,6,5),(30,35,42),[86,124],210
st,b,t,st2,R,nw,nl=optima(ks,ws,s,Q)
print('20 voters: types',ntypes(ks,ws,s,Q),st,'min',b,st2,'optima',sorted(R))
# all n from 20 on: pad first block; 5 rows stay optimal reps (ILP recount)
for P in (1,2,3,10):
    st,b,t,st2,R,_,_=optima((7+P,6,5),ws,s,Q); print(' pad',P,'n',20+P,'types',ntypes((7+P,6,5),ws,s,Q),'min',b,t,'optima',len(R))
sys.path.insert(0,str(root)); sys.dont_write_bytecode=True
from check import check
import extras
good=json.loads((root/'certificate.json').read_text()); check(good)
rg=random.Random(7); rej=0; reasons={}
for k in range(150):
    a=[r[:] for r in good]; i=rg.randrange(32); x,y=rg.sample(range(5),2); d=rg.choice([1,2,3])
    a[i][x]+=d; a[i][y]-=d
    if sorted(map(tuple,a))==sorted(map(tuple,good)): continue
    try: check(a); print('ACCEPTED BAD',a[i])
    except ValueError as e: rej+=1; reasons[str(e).split()[0]]=reasons.get(str(e).split()[0],0)+1
print('checker rejected',rej,reasons)
for d,k in (({'sizes':[13,21,8],'base':[787,1397],'steps':5},'max true step'),({'sizes':[13,21,8],'base':[787,1397],'steps':6},'one too many'),({'sizes':[34,55,21],'base':[5568,6724,11619,15359],'steps':6},'large steps')):
    try: print(k,extras.verify(d))
    except ValueError as e: print(k,'rejected:',e)
