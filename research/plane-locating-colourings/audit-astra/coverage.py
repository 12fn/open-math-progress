"""Check log coverage and count incidences in the independent tests."""
from collections import Counter
from pathlib import Path
from witnesses import orders

def totals():
    field={q for q in orders(1024) if q>=76}
    extra={q for q,(p,d) in orders(1024).items() if q>=76 and p!=2 and d%2==0}
    expected={(q,'field') for q in field} | {(q,'twisted') for q in extra}
    visited=set()
    pappus=set()
    attempts=Counter()
    for name in ['planes.log','planes2.log','planes3.log','planes4.log']:
        for line in Path(name).read_text().splitlines():
            if line.startswith('Pappus failure'):
                pappus.add(int(line.split()[2].split('=')[1]))
                continue
            a,b,x,y=line.split()
            q=int(a)
            assert (q,b) not in visited
            visited.add((q,b))
            assert int(x)>0 and int(y)>=0 and (int(y)>0)==(q>=81)
            attempts[int(x),int(y)]+=1
    assert expected==visited and pappus==extra
    print(len(field),'field planes and',len(extra),'other planes, orders',sorted(extra))
    print('trial counts (single,paired)',sorted(attempts.items()))
    def cost(family):
        return len(family),sum((q*q+q+1)*(q+1) for q,b in family)
    print('single',*cost(visited),'graphs and incidences')
    print('paired',*cost({(q,b) for q,b in visited if q>=81}),'graphs and incidences')
    full=set()
    badbits=[]
    for line in Path('marking.log').read_text().splitlines()[1:]:
        a,b,t,u,h,l,m,z=line.split()
        q=int(a)
        assert (q,b) in visited and (q,b) not in full
        full.add((q,b))
        t,u,h,l,m,z=map(int,(t,u,h,l,m,z))
        e=(q*q+q).bit_length()
        assert t==e+2*u+9 and 2*(u-1)**2<e<=2*u*u
        assert l>=2 and 1<=m<=u and z>=1
        badbits.append(h)
    assert len(full)==24
    print('marking',*cost(full),'graphs and incidences, maximum missing counts',min(badbits),'to',max(badbits))
    assert all('locating=0' in line for line in Path('cyclic.log').read_text().splitlines())
    assert len(Path('cyclic.log').read_text().splitlines())==2
    assert 'general position on both sides' in Path('flags.log').read_text()
    print('coverage OK')

if __name__=='__main__':
    assert __debug__
    totals()
