"""Rerun positive controls and demand rejection of bad certificates."""
import copy
from check import *
from topology import perm
from gapcheck import check_gap

rejected=0
def reject(label,run):
    global rejected
    try:run()
    except (ValueError, KeyError, IndexError, TypeError, ArithmeticError, StopIteration):
        rejected+=1
        return
    raise RuntimeError('accepted '+label)

src=inputs()
cert=certificates()
def read(k):return copy.deepcopy(cert[k])
for k in ('10_83','10_86','12n_23','12n_683','12a_457','11n_167','10_96'):
    c=read(k)
    verify(k,src[k],c)
    def bad(label):
        reject(k+' '+label,lambda:verify(k,src[k],b))
    N,pd=src[k]
    q=copy.deepcopy(pd)
    q[0][0]+=1
    reject(k+' PD label',lambda:verify(k,(N,q),c))
    q=copy.deepcopy(pd)
    q[0]=q[0][1:]+q[0][:1]
    reject(k+' crossing change',lambda:verify(k,(N,q),c))
    b=copy.deepcopy(c)
    b['start'][0][1]='1023' if c['start'][0][1]!='1023' else '0123'
    bad('initial permutation')
    b=copy.deepcopy(c)
    b['signature']=b['signature'][:-1]+('b' if b['signature'][-1]=='a' else 'a')
    bad('signature')
    b=copy.deepcopy(c)
    b['angles'][0]+=10**11
    bad('angle')
    b=copy.deepcopy(c)
    b['iso'][0]=b['iso'][1]
    bad('final permutation')
    b=copy.deepcopy(c)
    b['moves'].pop()
    bad('missing move')

reject('name swap',lambda:verify('10_86',src['10_86'],dict(read('10_83'),name='10_86')))
seen=set()
for k in src:
    c=read(k)
    for j,(typ,star,words) in enumerate(c['moves']):
        if typ in seen:continue
        verify(k,src[k],c)
        seen.add(typ)
        b=copy.deepcopy(c)
        b['moves'][j][1][1][0]=star[0][0]
        reject('repeated tetrahedron '+typ,lambda:verify(k,src[k],b))
    if len(seen)==5:break
require(seen==set('BC23F'),'move coverage')

for name in ('knots.tsv','exact.tsv','improved.tsv'):
    p=ROOT/name
    reject(name,lambda:match(p,p.read_text().replace('yes','open',1)))
doc=json.loads((ROOT/'supports.json').read_text())
check_gap(doc)
for i in range(2):
    b=copy.deepcopy(doc)
    key=next(iter(b[i]))
    b[i][key]=[0]*len(b[i][key])
    reject('zero support',lambda:check_gap(b))
import gapcheck, local
full=list(local.stars())
gapcheck.stars=lambda:iter(full[:70]+full[71:])
reject('one starting star missing',lambda:check_gap(doc))
gapcheck.stars=local.stars
check_gap(doc)
from example import example,family
b=json.loads((ROOT/'example.json').read_text())
example(b)
b['gap']+=1
reject('example interval',lambda:example(b))
b=json.loads((ROOT/'family.json').read_text())
b[0]['angles'][0]+=10**10
reject('family',lambda:family(b))
from two_bridge import compare
s=(ROOT/'exact.tsv').read_text()
compare(s)
reject('missing overlap',lambda:compare('\n'.join(l for l in s.splitlines() if not l.startswith('10_45\t'))))
require(rejected==64,'number of mutations')
print('rejected',rejected,'mutations')
