import json,snappy,ast
from database_knotinfo import link_list
from snappy import Manifold
C=json.load(open('../../two-knots/11n_179.json'))
rows={r['name']:r for r in link_list()[1:]} if True else 0
print(len(rows))
r=rows['11n_179']; print([k for k in r if any(s in k for s in ('crosscap','longitude','meridian','cusp','volume','genus','pd_','braid','dt_','boundary','date'))])
def prof(M):
    M=M.copy() if hasattr(M,'copy') else M
    c=M.cusp_neighborhood(); c.set_displacement(c.stopping_displacement())
    a,b=map(complex,c.translations())   # meridian, longitude
    return a,b
for n in ['11n_179','12n_669']:
    r=rows[n]
    pd=ast.literal_eval(r['pd_notation'])
    print(n,{k:r[k] for k in r if any(s in k for s in ('crosscap','longitude','meridian','cusp','volume','genus','dt_','boundary','symmetry'))})
    assert pd==json.load(open('../../two-knots/%s.json'%n))['pd']
    from spherogram import Link
    L=Link([tuple(x) for x in pd]); E=L.exterior(); H=Manifold(n.replace('_',''))
    print(' PD equal; comps',len(L.link_components),'vol',E.volume(),H.volume(),'isometric to census', E.is_isometric_to(H), [str(i) for i in E.is_isometric_to(H,return_isometries=True)][:2])
    for M,w in ((E,'PD'),(H,'HT')):
        a,b=prof(M)
        q=b/a
        print(' ',w,'mer',a,abs(a),'lon',b,abs(b),'area',abs((b*a.conjugate()).imag),'H=',abs((b*a.conjugate()).imag)/abs(a))
