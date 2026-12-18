import sys, json, glob, os
os.environ['MAXM']='6'
import mixgen as M
h=int(sys.argv[1])
S={}
for f in glob.glob('mixc/mix_h*.json'):
    hh=int(f.split('mix_h')[1].split('_')[0])
    if h//2-10<=hh<=h//2+10:
        c=json.load(open(f)); S.setdefault(c['h'],[]).append((c['top'],tuple(int(z) for z in c['vec']),f))
best=None
for Ns in ((20,),(18,),(16,),(14,),(12,)):
    c=M.try_mix(h,S,maxstates=1,Ns=Ns,ntry=6,tol=1.0e-4)
    for rdev,top,cert in c:
        if 4*top<=h+16 and (best is None or rdev<best[0]): best=(rdev,top,cert)
    if best and best[0]<=1.0e-4: break
print(h,'best dev',best[0],'top',best[1],'N',best[2]['N'],'d',best[2]['d'])
if best[0]<=1.5e-4:
    for f in glob.glob(f'mixc/mix_h{h}_*.json'): os.remove(f)
    json.dump(best[2],open(f'mixc/mix_h{h}_0.json','w'))
