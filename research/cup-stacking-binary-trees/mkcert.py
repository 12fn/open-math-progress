import sys, json, pickle, glob, os, re
from cs import solve, subtree, replay
os.makedirs("certs",exist_ok=True)
def direct(h):
    V=subtree(1,h); n=len(V)
    mv=solve(V,{1:n},None,tl=300)
    assert isinstance(mv,list)
    json.dump({'h':h,'moves':mv},open(f"certs/direct_h{h}.json","w"))
def conv(fn):
    r=json.load(open(fn)); K=r['K']; P=pickle.load(open(f"blocks{K}.pkl","rb"))
    base=[[pop,cnt,[list(m) for m in P[tuple(tuple(t) for t in pop)]]] for pop,cnt in r['base']]
    r['base']=base
    json.dump(r,open(f"certs/shave_h{r['h']}_K{K}.json","w"))
if __name__=="__main__":
    if sys.argv[1]=='direct':
        for h in map(int,sys.argv[2:]): direct(h)
    else:
        for fn in glob.glob("sched/K*_h*.json"): conv(fn)
