"""Three pairs of knots whose maximal heights agree to 30 decimals. No claim of equality."""
from check import *
from database_knotinfo import link_list
rows={r['name']:r for r in link_list()[1:]}
for i,j,n in [(206,227,12302135230278308265960040407030),
              (364,365,12179344041971496420012273369849),
              (671,682,12138608544169864787738287820358)]:
    for num in [i,j]:
        k='12n_'+str(num)
        pd=json.loads(rows[k]['pd_notation'])
        d=read(k)
        check(pd,d)
        check(pd,d,(arb(n)/10**30,arb(n+1)/10**30))
        print(k,n,'< Hmax * 10^30 <',n+1,flush=True)
        try: check(pd,d,(arb(n-1)/10**30,arb(n)/10**30))
        except ValueError as exc:
            if str(exc)!='fine upper':raise
        else:raise ValueError('false interval passed')
