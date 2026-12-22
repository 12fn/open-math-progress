from check import *
def audit():
    P=json.load(open('movies.json'));R=release();c=json.load(open('certificates.json'));chains=json.load(open('congruences.json'))
    stats=collections.Counter();total=collections.Counter()
    print("Release intervals", [sum(x["Genus-4D"].startswith("[") for x in data.values()) for data in R])
    print("Coefficient heights",collections.Counter(max((abs(k) for v in x["basis"] for k in v),default=0) for x in c.values()))
    assert {n for n,x in R[-1].items() if x["Genus-4D"].startswith("[")}=={d["name"] for d in workbook() if d["smooth_four_genus"].startswith("[")}
    for d in workbook():
        name=d['name'];x=c[name];t=x['top'];z=x['cyclic'];s=d['smooth_four_genus']
        total[t]+=1
        assert s==R[-1][name]['Genus-4D'].replace(';',',')
        if s.isdigit() and t==int(s) and t==json.loads(d['topological_four_genus'])[0]:
            stats['already forced',x['lower'][0]]+=1
        if x['lower'][0] in ['double','singular','cyclic']:
            H=sym(x['V']);rank=len(H)-(2 if x['lower'][0]=='double' else 1)
            print('exceptions',name,det(H),inertia(H),[det(sub(H,I)) for I in itertools.combinations(range(len(H)),rank)])
        if t is not None and s.isdigit():
            assert t<=int(s)
            if t<int(s):
                assert int(s)==t+1
                f=[v[name] for v in R]
                assert f[-1]['Genus-4D']==f[1]['Genus-4D']==s
                if f[0]['Genus-4D']==s:assert f[0]['Genus-4D_lower_bound_source']=='LinkInfo'
                else:assert f[1]['Genus-4D_lower_bound_source']=='nu_s_knotjob'
                stats['separation',f[1]['Genus-4D_lower_bound_source'],t]+=1
                if t==0:print('planar separation',name)
        if s=='[0,1]' and t==1:
            assert name in P
            stats['smooth one',d['components']]+=1
        if t!=z:
            print('cyclic exception',name,t,z)
            H=sym(x['V']);D=abs(det(H));p=x['lower'][1]
            possible={inertia(H)[0]*D//(u*u) for u in range(p,math.isqrt(D)+1,p) if u%2 and D%(u*u)==0}
            if t is None:assert possible=={'L11a192{0}':{2},'L11n118{1}':{-8}}[name]
            print('necessary rank-one form',name,possible)
        if name in annulus9:
            assert x['basis'] and z==0
            B=x['basis']
            print(name,len(B)//2,[(-1)**i*det([r[:i]+r[i+1:] for r in B]) for i in range(len(B)+1)])
        if name in minor4:
            H=sym(x['V']);_,p,i=x['lower']
            print(name,len(H),p,i+1,det(sub(H,[k for k in range(len(H)) if k!=i])))
    print(total,stats,collections.Counter(v[2] for v in chains.values()))
if __name__=='__main__':audit()
