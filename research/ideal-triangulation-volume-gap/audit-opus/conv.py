"""census triangulations and the author's 6..30-tetrahedron family -> my gluing format"""
import snappy,json,pickle,random
def par(p): return sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))&1
def conv(s):
    M=snappy.Triangulation(s); M.simplify if 0 else None
    F=M._to_string().split('\n')
    import regina
    T=regina.Triangulation3(M._to_string()); T.orient()
    return tuple(tuple((T.tetrahedron(t).adjacentTetrahedron(f).index(),tuple(T.tetrahedron(t).adjacentGluing(f)[i] for i in range(4))) for f in range(4)) for t in range(T.size()))
out=[conv(s) for s in json.load(open('census57.json'))]
fam=json.load(open('../family.json'))
out+=[conv(c['signature']) for c in fam]+[conv(json.load(open('../example.json'))['signature'])]
# random retriangulations with one 5, one 7
random.seed(1); seen=set()
C=[M for t in range(5,10) for M in snappy.OrientableCuspedCensus(tets=t)[:3000]]
random.shuffle(C)
for M in C[:9000]:
    for _ in range(6):
        N=M.copy(); N.randomize(); g=N.edge_valences()
        if g.get(5)==1 and g.get(7)==1 and set(g)<={5,6,7}:
            s=N.triangulation_isosig(decorated=False)
            if s not in seen: seen.add(s); out.append(conv(N._to_string()))
for G in out:
    for r in G:
        for u,p in r: assert par(p)
print(len(out),sorted(map(len,out))); pickle.dump(out,open('real57.pkl','wb'))
