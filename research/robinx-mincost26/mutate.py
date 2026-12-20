#!/usr/bin/env python3
"""Negative tests. Use temporary copies only, never change the certificates."""
import argparse
import io
import lzma
import subprocess
import tempfile
from pathlib import Path
from xml.etree import ElementTree as ET
from check import D, read_instance, audit_schedule, audit_dual
from check_tree import verify

parser = argparse.ArgumentParser()
parser.add_argument('--tree',type=Path,default=D/'cert/tree.txt.xz')
parser.add_argument('--target',type=int,default=10850)
parser.add_argument('--cpp',type=Path)
args = parser.parse_args()
def reject(label, operation, expected):
    try:
        operation()
    except ValueError as exc:
        if expected not in str(exc): raise
        print('rejected',label,'-',str(exc))
    else:
        raise RuntimeError('accepted '+label)

def cpp_reject(path, prefix, reason):
    if not args.cpp: return
    result = subprocess.run([args.cpp,str(args.target),path],input=prefix,text=True,
                            capture_output=True)
    if result.returncode!=1 or ('REJECTED '+reason) not in result.stderr:
        raise RuntimeError(str(result))

sol = D/'cert/schedule.xml'
dual = D/'cert/lower.txt'
cost = read_instance()
audit_schedule(sol, cost)
audit_dual(dual, cost)
(D/'.tmp').mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=D/'.tmp') as tmp:
    path = Path(tmp)/'mutant'
    for label,why,cpp in [
        ('self match','bad or repeated pair','invalid game'),
        ('slot 25','unpriced slot','invalid game'),
        ('missing game','incomplete','count or total'),
        ('duplicate','bad or repeated pair','repeated meeting'),
        ('false total','incorrect objective','count or total')]:
        raw = ET.parse(sol)
        g = raw.find('Games')
        if label=='self match': g[0].set('away',g[0].get('home'))
        if label=='slot 25': g[0].set('slot','25')
        if label=='missing game': g.remove(g[0])
        if label=='duplicate': g[1].attrib.update(g[0].attrib)
        if label=='false total': raw.find('MetaData/ObjectiveValue').set('objective','0')
        raw.write(path)
        reject(label,lambda: audit_schedule(path,cost),why)
        cpp_reject(path,'',cpp)
    rows=dual.read_text().splitlines()
    rows[1]='2000000000 '+' '.join(rows[1].split()[1:])
    path.write_text('\n'.join(rows))
    reject('inflated edge price',lambda:audit_dual(path,cost),'bad inequality')
    rows=dual.read_text().splitlines()
    rows[27]=' '.join(rows[27].split()[:-1])
    path.write_text('\n'.join(rows))
    reject('even cut',lambda:audit_dual(path,cost),'bad odd set')

with (lzma.open if args.tree.suffix=='.xz' else open)(args.tree,'rt') as f:
    prefix=''
    for row in f:
        if row.startswith('L '):
            leaf=row
            break
        prefix+=row
def tree_reject(label,data,why,cpp):
    reject(label,lambda:verify(io.StringIO(data),args.target),why)
    cpp_reject(sol,data,cpp)
tree_reject('missing subtree',prefix+leaf,'incomplete tree','truncated proof')
bad=leaf.split()
bad[1]=str(int(bad[1])-100000000)
tree_reject('bad leaf bound',prefix+' '.join(bad)+'\n','proves only','insufficient bound')
bad=leaf.split()
bad[-1]='1'
tree_reject('wrong sign',prefix+' '.join(bad)+'\n','bad leaf potentials','negative penalty')
tree_reject('out-of-range branch','B 8125\n','unknown branch','branch range')
print('Mutation checks passed')
