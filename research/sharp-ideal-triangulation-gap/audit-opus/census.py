"""Deficit c*v3-V over SnapPy's orientable cusped census (<=10 tetrahedra; complexity = census size)."""
import warnings; warnings.filterwarnings('ignore')
import snappy, collections
v3=1.0149416064096536250212025542745
rows=[];cnt=collections.Counter();bad=0
for M in snappy.OrientableCuspedCensus:
    n=M.num_tetrahedra(); nm=M.name()
    c=10 if nm.startswith('o10') else 9 if nm.startswith('o9') else {'m':None,'s':6,'v':7,'t':8}[nm[0]]
    if c is None: c=n
    if c!=n: bad+=1
    cnt[c]+=1
    rows.append((c*v3-float(M.volume()),nm,c,M.num_cusps(),str(M.solution_type())))
rows.sort()
print('manifolds by c',dict(cnt),'census default tri size != c:',bad)
print('zero deficit (<1e-9):',sum(abs(r[0])<1e-9 for r in rows),' negative beyond rounding:',sum(r[0]<-1e-9 for r in rows))
print('0<d<0.1:');[print(*r) for r in rows if 1e-9<r[0]<0.1]
print('next 25 after:');[print(*r) for r in [r for r in rows if r[0]>=0.1][:25]]
print('smallest positive per c:')
for c in sorted(cnt):
    p=[r for r in rows if r[2]==c and r[0]>1e-9]
    print(c,*(min(p)[:2] if p else ("none",)))
