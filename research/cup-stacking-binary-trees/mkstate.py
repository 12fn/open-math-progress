# (untrusted) collect the base states referenced by mix certificates and write them as shave certificates with block moves
import json, glob, os, pickle
from mix import final_pop
os.makedirs('certs_state',exist_ok=True)
P=pickle.load(open("blocks3.pkl","rb"))
need=set()
mixkeys=set()
for f in glob.glob('mixc/mix_h*.json'):
    c=json.load(open(f)); mixkeys.add((c['h'],c['top'],tuple(int(z) for z in c['vec'])))
for f in glob.glob('mixc/mix_h*.json'):
    c=json.load(open(f))
    for q in c['classes']:
        key=(c['v0']+q[0],q[1],tuple(int(z) for z in q[2]))
        if key not in mixkeys: need.add(key)
found=set()
for f in sorted(glob.glob('base/K3_h*.json'))+sorted(glob.glob('sched/K3_h*.json')):
    r=json.load(open(f)); top,vec=final_pop(r); key=(r['h'],top,vec)
    if key in need and key not in found:
        found.add(key)
        r['base']=[[pop,cnt,[list(m) for m in P[tuple(tuple(t) for t in pop)]]] for pop,cnt in r['base']]
        r['Lmax']=top; r['steps']=[s for s in r['steps'] if s[0]<=top]
        json.dump(r,open(f"certs_state/state_h{r['h']}_L{top}_{len(found)}.json","w"))
print('needed',len(need),'written',len(found),'missing',sorted(need-found)[:5])
