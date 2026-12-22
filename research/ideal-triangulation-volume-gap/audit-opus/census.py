import snappy,collections,heapq,time
v3=float(snappy.Manifold('m004').high_precision().volume())/2
rows=[];eq=[];neg=[];cnt=collections.Counter();deg=[]
for M in snappy.OrientableCuspedCensus:
    c=M.num_tetrahedra();cnt[c]+=1
    d=c*v3-float(M.volume())
    if d<-1e-9: neg.append(M.name())
    elif d<1e-8: eq.append((M.name(),c,d))
    else: rows.append((d,M.name(),c,M.num_cusps()))
    if d<0.12:
        g=sorted(M.edge_valences().items()); 
        if g and M.edge_valences().get(5)==1 and M.edge_valences().get(7)==1 and len(g)<=3: deg.append(M._to_string())
rows.sort()
print(dict(cnt),'total',sum(cnt.values()),'equal',len(eq),'max |d| there',max(abs(x[2]) for x in eq),'negative',neg)
print('below .078:',[r for r in rows if r[0]<.078]); print(*rows[:12],sep='\n')
for r in rows[:3]:
    M=snappy.Manifold(r[1]).high_precision(); print(r[1],M.num_tetrahedra()*snappy.ManifoldHP('m004').volume()/2-M.volume(),M.identify() if hasattr(M,'identify') else '', M.triangulation_isosig(decorated=False))
import json;json.dump(deg,open('census57.json','w'));print('5-7 census triangulations',len(deg))
