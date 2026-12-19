"""Corrupt certificates in memory. All clean inputs must pass first."""
import sys
sys.dont_write_bytecode=True
import verify as v
import json
import packing
from copy import deepcopy
from check import verify_blocks,Stock
n=0
def bad(f,*args):
    global n
    try:f(*args)
    except (AssertionError,KeyError,IndexError,ValueError):
        n+=1;return
    raise RuntimeError(f'unexpected acceptance by {f.__name__}')

def run():
    # A small packing with pairs, triples, and unequal assignments.
    supply=[6,12,3,9]
    rows=list(packing.allocate(42,supply,[(405,3,10)]))
    packing.verify(42,supply,{405:3},rows)
    bad(packing.verify,42,supply,{405:3},rows[:-1])
    bad(packing.verify,42,[6,13,3,9],{405:3},rows)
    bad(packing.verify,42,supply,{405:3},[(405,3,(0,0,0,10))])

    blocks=json.loads((v.here/'blocks.json').read_text())
    verify_blocks(blocks)
    for i in range(4):
        d=deepcopy(blocks);d[i].pop();bad(verify_blocks,d)
    for fn in sorted(v.here.glob('z*.json')):
        d=json.loads(fn.read_text());args=d['m'],d['l'],d['c']
        v.old.check_z_moves(*args,d['moves'])
        bad(v.old.check_z_moves,*args,d['moves'][:-1])
        bad(v.old.check_z_moves,*args,[[1,1]]+d['moves'])
    for h in (15,16):
        d=json.loads((v.here/f'leaf{h}.json').read_text())
        v.old.check_target_moves(h,h,d['moves'])
        bad(v.old.check_target_moves,h,h,d['moves'][:-1])
        bad(v.old.check_target_moves,h,h-1,d['moves'])
    for fn in sorted((v.here/'bank').glob('*.gz'))+sorted((v.here/'wide').glob('*.gz')):
        w,m,l,*extra=map(int,fn.stem.split('_'))
        if extra:l=-1
        rows=v.read(fn)
        v.check(rows,w,m,l)
        bad(v.check,rows,w+1,m,l)
        a=rows[0][1][0]
        rows[0][1][0]=[a[0],a[0]]
        bad(v.check,rows,w,m,l)
        rows[0][1][0]=a
        if rows[-1][0]=='tail':
            rows[-1][1]+=1
            bad(v.check,rows,w,m,l)
            rows[-1][1]-=1
        op=next((r[2][0] for r in rows if len(r)==3 and r[2]),None)
        if op:
            op[3].append(4)
            bad(v.check,rows,w,m,l)
            op[3].pop()
            op[1]+=100000
            bad(v.check,rows,w,m,l)
    stock=Stock(False,False)
    stock.primers()
    for f in ('bands','xs','sevens'):
        rows=v.read(v.here/(f+'.gz'))
        for r in rows[::max(1,len(rows)//100)]+rows[-1:]:
            stock.row(r)
            for i in (3,4,5):
                z=deepcopy(r);z[i]=0
                bad(stock.row,z)
            for i in range(len(r[-1])):
                z=deepcopy(r);z[-1][i][2]=-1
                bad(stock.row,z)
                z=deepcopy(r);z[-1][i][1]+=10000
                bad(stock.row,z)
        del rows
    # Exclude one necessary high-tail base, then alter one density.
    saved=dict(stock.Z)
    for tag in list(stock.Z):
        if tag[1:]==(100,101):
            del stock.Z[tag]
    bad(stock.primers)
    stock.Z=saved
    key=(90,12,87,35)
    counts=stock.donors[key]
    stock.donors[key]=(87,0,0,0)
    bad(stock.primers)
    stock.donors[key]=counts
    stock.primers()
    # Check the coverage assertions themselves with an isolated hole
    # in each of the two long ranges. Do not write any altered files.
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        stock.all_rows()
        stock.closure()
        saved=stock.level.pop((65535,3))
        bad(stock.closure)
        stock.level[65535,3]=saved
        saved=stock.X.pop(32768)
        bad(stock.closure)
        stock.X[32768]=saved
        stock.closure()
    print(f'{n} corruptions rejected.')
if __name__=='__main__':run()
