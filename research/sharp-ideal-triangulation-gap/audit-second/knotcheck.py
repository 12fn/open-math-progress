"""Check the two PD certificates with the parent and base checkers."""
import sys,json,csv
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0,'paper')
import witness,bounds
import topology as top
# The earlier result has its own topology.py, used only by its check.py.
del sys.modules['topology']
sys.path.insert(0,'earlier')
import check as old
sys.path.remove('earlier')
sys.modules['topology']=top
def rows(name): return {r['knot']:r for r in csv.DictReader(open('paper/'+name+'.tsv'),delimiter='\t')}
src=old.inputs()
prev=rows('previous')
ch=rows('changes')
match={k for k,r in prev.items() if r['exact']=='yes'}
fresh={k for k,r in ch.items() if r['exact']=='yes'}
assert set(src)==set(prev) and len(match)==386 and len(fresh)==21 and not match&fresh
extra={'10_32':12,'12n_783':18}
assert not set(extra)&(match|set(ch))
close={k for k,r in prev.items() if Q('0.088167')<Q(r['gap_hi']) and Q(r['gap_lo'])<Q('0.0893')}
print('rows between old and new cutoffs',sorted(close))
for k in close:
    print(k,prev[k]['gap_lo'],prev[k]['gap_hi'],prev[k]['lower'],prev[k]['upper'])
for k,n in extra.items():
    obj=json.loads(Path(k+'.json').read_text())
    r=old.verify(k,src[k],obj)
    assert list(map(str,r))==list(prev[k].values())
    T=top.replay(obj)
    assert top.count(T)==n+1
    orbits=set()
    for i in range(n+1):
        for p in range(4):
            for q in range(p):
                orbits.add(frozenset(top.orbit(T,i,(p,q))))
    assert len(orbits)==n+1
    v=witness.volume(witness.system(n+1,orbits),obj['angles'])
    d=bounds.add(bounds.times(n,bounds.V),bounds.neg(v))
    print(k,len(obj['moves']),'moves',obj['signature'],'V*10^24',v,'gap*10^24',d)
    assert Q('0.088167')<Q(d[0],bounds.U)<=Q(d[1],bounds.U)<Q('0.0892')
print('equal endpoints after two new bounds',len(match|fresh|set(extra)),'of',len(src))
