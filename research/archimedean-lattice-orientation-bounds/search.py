import gzip
import subprocess,json,sys,glob,decimal
from make import base
for f in sorted(sys.argv[1:] or glob.glob('data/[!r]*.json')):
    n,k,w,V,E,A=json.load(open(f));print(n,k,flush=True)
    edges=E+[[i,-1,0] for i in A]
    data=' '.join(str(x) for x in [len(V),len(edges)]+sum(edges,[]))
    p=subprocess.run(['./find','80'],input=data,text=True,capture_output=True,check=True)
    print(p.stderr.splitlines()[-1],flush=True)
    D=decimal.Decimal
    out=[]
    for line in p.stdout.splitlines():
        *s,x=line.split()
        out.append(list(map(int,s))+[int(D(x)*10**40)])
    json.dump(sorted(out),gzip.open(f[:-5]+'.vec.gz','wt'),separators=(',',':'))
    print(float(p.stderr.splitlines()[-1].split()[2+(k=='U')])**(1/(w*len(set(i for face in base(n)for i,x,y in face)))),flush=True)
