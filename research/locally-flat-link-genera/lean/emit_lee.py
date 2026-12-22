import sys
sys.path.insert(0,'.')
from check import *
C=json.load(open('certificates.json'));L=json.load(open('lee.json'));R=release()
out=Path('lean/gaps');out.mkdir(exist_ok=True)
idx=0
for d in workbook():
    n=d['name']
    if n not in L:continue
    s,_=pd(d,R[0][n]);p=parse(d['pd_notation_vector'])
    v,a=L[n]
    nxt={}
    for x,y,z,w in p:nxt[x]=z
    for (x,y,z,w),h in zip(p,s):
        if h>0:nxt[w]=y
        else:nxt[y]=w
    parts=cycles(nxt)
    terms=[]
    for b,q,den in a:
        assert den==1
        flip=0
        if b<0:
            for flags in itertools.product([0,1],repeat=len(parts)):
                F={i:g for l,g in zip(parts,flags) for i in l}
                flip=sum(1<<i for i,j in F.items() if j)
                if sum(1<<i for i,((x,y,_,_),h) in enumerate(zip(p,s)) if (v*h<0)^(F[x]!=F[y]))==-b-1:break
            else:raise ValueError(n)
        terms.append((b,q,flip))
    nm=n.replace('{','_').replace('}','').replace(',','')
    with open(out/f'G{idx//5:02}.lean','a' if idx%5 else 'w') as f:
        if idx%5==0:f.write('import Lee\nopen Annuli\nset_option maxHeartbeats 15000000\nset_option maxRecDepth 8000\n')
        f.write(f'theorem gap{nm} : lee {p} {s} {len(parts)} {C[n]["top"]+1} ({v}) {terms} = true := by decide +kernel\n#print axioms gap{nm}\n')
    idx+=1
assert idx==75
