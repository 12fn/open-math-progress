"""Referee's corruption tests for the certificates and the finite search.
Adapted to the published layout: the PD code is an argument of verify, not a
field of the certificate."""
import sys,json,copy,random
sys.path.insert(0,'..')
from check import *
import gapcheck,local,topology
random.seed(5)
src=inputs(); C=certificates(); rd=lambda k:copy.deepcopy(C[k])
res={}
def t(label,f):
    try: r=f(); res.setdefault(label,[]).append('ACCEPTED')
    except (ValueError,KeyError,IndexError,TypeError,ArithmeticError,StopIteration,AssertionError) as e: res.setdefault(label,[]).append('rejected')
ks=random.sample(list(src),12)
for k in ks:
    N,pd=src[k]; c=rd(k); verify(k,src[k],c)
    # 1 crossing change in the source diagram
    for i in range(len(pd)):
        q=copy.deepcopy(pd); a,b,x,y=q[i]; q[i]=[b,x,y,a]
        d=copy.deepcopy(c); t('crossing change in the source',lambda:verify(k,(N,q),d))
    # 2 someone else's moves/signature under this PD
    o=random.choice([z for z in src if z!=k]); d=rd(o); d['name']=k; t('other knot certificate relabelled',lambda:verify(k,src[k],d))
    # 3 random gluing word/permutation edits inside moves
    for _ in range(25):
        d=copy.deepcopy(c); m=random.choice(d['moves']); s=random.choice(m[1]); p=list(s[1]); i,j=random.sample(range(4),2); p[i],p[j]=p[j],p[i]; s[1]=''.join(p); t('swap two labels in a move',lambda:verify(k,src[k],d))
    for _ in range(10):
        d=copy.deepcopy(c); i=random.randrange(len(d['moves'])); d['moves'].insert(i,copy.deepcopy(d['moves'][i])); t('duplicate a move',lambda:verify(k,src[k],d))
    # 4 claimed upper endpoint one lower than certificate size
    t('upper endpoint below size',lambda:verify(k,(topology.count(topology.replay(c,pd))-1,pd),c))
    # 5 another signature with matching size
    e=[z for z in src if z!=k and len(C[z]['signature'])==len(c['signature'])][0]; d=copy.deepcopy(c); d['signature']=rd(e)['signature']; t('foreign signature',lambda:verify(k,src[k],d))
print({a:{x:b.count(x) for x in set(b)} for a,b in res.items()}); res.clear()
doc=json.loads((ROOT/'supports.json').read_text())
def cg(d):
    return gapcheck.check_gap(d)
for i in (0,1):
    for key in random.sample(list(doc[i]),6):
        d=copy.deepcopy(doc); del d[i][key]; t('delete one support',lambda:cg(d))
        d=copy.deepcopy(doc); d[i][key]=[-x for x in d[i][key]]; t('negate one support',lambda:cg(d))
        d=copy.deepcopy(doc); d[i][key]=[int(x*1.6) for x in d[i][key]]; t('scale one support by 1.6',lambda:cg(d))
d=copy.deepcopy(doc); d[0]['110000.110000.100000']=[12,6]; t('extra unused support',lambda:cg(d))
print({a:{x:b.count(x) for x in set(b)} for a,b in res.items()}); res.clear()
# code-level: silently drop one of the 141 records from the enumeration
S=list(local.stars()); acc=0; orig=gapcheck.stars
for i in range(0,141,3):
    gapcheck.stars=lambda i=i: iter(S[:i]+S[i+1:])
    try: r=cg(doc); acc+=1
    except ValueError: pass
gapcheck.stars=orig
print('verifier with one of 141 star records dropped: still says verified in',acc,'of',len(range(0,141,3)))
