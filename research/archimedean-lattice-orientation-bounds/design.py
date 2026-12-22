from make import *
for n in names+['d'+s for s in names if s not in ['T','S','dT']]:
    for k in ['U','L']:
        w={'tdT':7,'tS':8,'tmT':5,'dT':9,'mT':8,'mmT':5,'S':13,'E':6,'Q':6,'H':3,'T':12,'dtdT':7,'dtS':11,'dtmT':6,'dmT':7,'dmmT':5,'dE':5,'dQ':5,'dH':3}[n]
        c,g=best(n,w,k)
        if not g:print(n,k,'failed');continue
        print(n,k,w,len(g[3]),c,len(set(j for i,j,d in g[4] if d)),flush=True)
        json.dump(g,open('data/'+n+k+'.json','w'))
