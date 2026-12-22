"""Bibliographic cross-check only. Compare the Zekovic et al. DT codes with
the current KnotInfo names using Regina then numerical SnapPy isometries.
Supply the text from pdftotext -layout of KauffmanKnots13.pdf as stdin.
"""
import sys,re,regina as R,snappy,json,collections
D=json.load(open('rows.json'))
index=collections.defaultdict(list)
for k,(_,_,p) in D.items():
    if len(p)==13:
        v=R.Link.fromPD(p).jones()
        index[v.str()].append(k)
        w=R.Laurent(v);w.invertX()
        if v!=w:index[w.str()].append(k)
seen=set();pairs=[]
for z in re.findall(r'8813<,\s*8([^<>]+?)<<',sys.stdin.read()):
    if '-' not in z:continue
    p=tuple(map(int,z.replace(' ','').split(',')))
    if p in seen:continue
    seen.add(p)
    if sorted(map(abs,p))!=list(range(2,27,2)) or sum(i<0 for i in p)!=1:raise ValueError(p)
    L=R.Link.fromDT(list(p))
    A=snappy.Manifold('DT:['+','.join(map(str,p))+']')
    names=[]
    for k in index[L.jones().str()]:
        B=snappy.Link(D[k][2]).exterior()
        try:
            if any(f.extends_to_link() for f in A.is_isometric_to(B,return_isometries=True)):
                names.append(k)
        except RuntimeError:pass
    if len(names)!=1:raise ValueError((names,p))
    pairs.append(names[0])
    print(names[0],*p)
print('# pairs',len(pairs),'numerically matched knot names',len(set(pairs)))
