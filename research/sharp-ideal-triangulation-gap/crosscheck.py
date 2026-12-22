"""Optional second evaluation of the inequalities and full replay of the earlier table.

    python3 -B crosscheck.py EARLIER

EARLIER is the folder of the earlier result, ideal-triangulation-volume-gap. It provides
the 2,772 certificates and the programs that check them. Needs python-flint 0.9.0 and
database_knotinfo 2026.12.16. Nothing is written.
"""
import importlib
import json
import sys
from pathlib import Path
from functools import cache
import check
import bounds
from bounds import require, U, DEN

HERE = Path(__file__).resolve().parent

def earlier(folder):
    """Import check, metrics and example of the earlier result.

    Some of its files have the same names as ours, so ours are set aside
    while its modules are loaded."""
    root = Path(folder).resolve()
    require((root/'certificates.jsonl.xz').is_file(),'no certificates in '+str(root))
    ours = {}
    for path in root.glob('*.py'):
        if path.stem in sys.modules:
            ours[path.stem] = sys.modules.pop(path.stem)
    sys.path.insert(0,str(root))
    found = [importlib.import_module(m) for m in ('check','metrics','example')]
    sys.path.remove(str(root))
    require(all(Path(m.__file__).parent==root for m in found),'wrong modules')
    for name,module in ours.items():
        sys.modules[name] = module
    return found

if len(sys.argv)!=2:
    sys.exit(__doc__)
old,metrics,example = earlier(sys.argv[1])
arb,fmpq,lob = metrics.arb,metrics.fmpq,metrics.lob
v,_ = metrics.constants()
original = bounds.support

@cache
def compare(b,c):
    upper = original(b,c)
    if c==0:
        require(upper==0,'constant')
        return upper
    # Evaluate the exact supremum by the sine law at the stationary point.
    w = [arb(fmpq(k,DEN)) for k in (0,b,c)]
    s = [x.exp() for x in w]
    val = -v
    for j,a in enumerate(s):
        d,e = s[j-1],s[j-2]
        require(a<d+e,'strict triangle')
        theta = ((d*d+e*e-a*a)/(2*d*e)).acos()
        val += lob(theta)+w[j]*(theta-arb.pi()/3)
    require(val*U<upper and val*U>upper-10**12,'tangent enclosure')
    return upper

def supports():
    _,g = example.example(json.loads((HERE/'example.json').read_text()))
    lo,hi = check.witness.check()
    require(lo<g*U<hi,'gap cross-check')
    bounds.support = compare
    bounds.charge()
    with open(HERE/'tree.txt') as f: check.verify(f)
    require(compare.cache_info().currsize==9053,'cost count')
    print('Arb agreement',g,compare.cache_info(),flush=True)

def table():
    src = old.inputs()
    cert = old.certificates()
    require(set(cert)==set(src) and len(src)==2772,'certificate list')
    new = {r['name']:r for r in json.loads((HERE/'changes.json').read_text())}
    require(len(new)==32 and new.keys()<=src.keys(),'keys')
    for name,r in new.items():
        # The earlier file leaves out the PD code, which comes from KnotInfo.
        require(r=={**cert[name],'pd':src[name][1]},'earlier record')
    rows = [old.verify(name,a,cert[name]) for name,a in src.items()]
    require(old.table(rows).encode()==(HERE/'previous.tsv').read_bytes(),'previous table')
    print('Identical earlier rows',len(rows),flush=True)

if __name__=='__main__':
    supports()
    table()
    print('OK cross-check')
