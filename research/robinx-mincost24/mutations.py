"""Positive controls followed by deliberately damaged certificates."""
import copy
from pathlib import Path
import tempfile
import xml.etree.ElementTree as ET
import check
import compare
import check_bound

D=Path(__file__).resolve().parent/'certificates'
CERT=D/'MinCost24.xml'
DUAL=D/'lower.dual'

def reject(fn,path,reason):
    try:
        fn(path)
    except ValueError as e:
        print('rejected',reason,'by',fn.__name__,str(e))
        return
    raise RuntimeError(f'{fn.__name__} accepted {reason}')

def test(tmp):
    if check.check(CERT)!=compare.compare(CERT):
        raise RuntimeError('scoring disagreement')
    check_bound.verify(DUAL)
    sol=ET.parse(CERT)
    bad=tmp/'test.xml'
    for reason in ['self game','missing game','repeated pair','team collision',
                   'outside priced domain','home-away swap','wrong value']:
        d=copy.deepcopy(sol)
        games=d.find('Games')
        g=games[0]
        if reason=='self game':
            g.set('home',g.get('away'))
        if reason=='missing game':
            games.remove(g)
        if reason=='repeated pair':
            games[1].attrib.update(g.attrib)
        if reason=='team collision':
            g.set('slot',str((int(g.get('slot'))+1)%23))
        if reason=='outside priced domain':
            g.set('slot','23')
        if reason=='home-away swap':
            costs=check.costs()
            for m in games:
                h,a,r=(int(m.get(f)) for f in ['home','away','slot'])
                if costs[h,a,r]!=costs[a,h,r]:
                    m.set('home',str(a))
                    m.set('away',str(h))
                    break
        if reason=='wrong value':
            obj=d.find('MetaData/ObjectiveValue')
            obj.set('objective',str(int(obj.get('objective'))-1))
        d.write(bad)
        for fn in (check.check,compare.compare):
            reject(fn,bad,reason)
    for reason in ['inflated dual price','positive cut multiplier','even subset','repeated row','weak bound']:
        rows=DUAL.read_text().splitlines()
        if reason=='inflated dual price':
            rows[1]=str(10**15)
        if reason=='positive cut multiplier':
            rows[-1]='1 '+rows[-1].split(' ',1)[1]
        if reason=='even subset':
            rows[-1]=rows[-1].rsplit(' ',1)[0]
        if reason=='repeated row':
            rows[-1]+=' 2 2'
        if reason=='weak bound':
            rows[1]=str(int(rows[1])-10000000)
        path=tmp/'test.dual'
        path.write_text('\n'.join(rows)+'\n')
        reject(check_bound.verify,path,reason)

if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=D) as tmp:
        test(Path(tmp))
    print('Mutation tests passed')
