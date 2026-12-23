"""Sanity test: check_tree6.py must reject damaged certificates, with its own message. A crash is not counted as a rejection.
(A single rule instance may be removed without harm: the certificates contain redundant instances.)
usage: mutate6.py c4.json               damages the tree for length 4 in 1308 ways and checks the numbers of rejections
       mutate6.py c5.json OUTPUT.json   writes one damaged copy of the tree for length 5: a legal cycle that survives at the deepest
                                        node with children is declared refuted, by the rule clauses of the type before it"""
import itertools,json,copy,sys,tempfile,os,functools,random
if not __debug__: sys.exit('run without -O')
import check_tree6 as K
K.clause_ok=functools.lru_cache(None)(K.clause_ok); random.seed(0)
J=json.load(open(sys.argv[1])); nodes=[]
def walk(T,path):
    nodes.append(path)
    for j,r in enumerate(T['list']):
        if 'child' in r: walk(r['child'],path+[j])
walk(J['tree'],[])
def at(M,path):
    T=M['tree']
    for j in path: T=T['list'][j]['child']
    return T
def accepted(M):
    f=tempfile.NamedTemporaryFile('w',suffix='.json',delete=False); json.dump(M,f); f.close()
    try: K.main(f.name,1); return True
    except K.Rejected: return False
    finally: os.unlink(f.name)
if len(sys.argv)>2:
    M=copy.deepcopy(J); p=max((p for p in nodes if any('child' in r for r in at(M,p)['list'])),key=len); L=at(M,p)['list']
    j=next(j for j,r in enumerate(L) if 'child' in r); r=L[j]; r.pop('child'); r['proof']=next(x['proof'] for x in L if x.get('proof')); r.setdefault('drop',[])
    json.dump(M,open(sys.argv[2],'w')); print('damaged copy written: node',p,'type',r['w']); sys.exit()
R0=K.refute; top=[0]; cmp=[0,0]
def R(cl,legal,ban):                 # compare every verdict of refute with a plain enumeration of all truth values
    if top[0]: return R0(cl,legal,ban)
    top[0]=1; a=R0(cl,legal,ban); top[0]=0
    U=sorted({c for C in cl for s,c in C if c not in legal and not ban(c)})
    if len(U)<=12:
        look=lambda c,v: True if c in legal else v.get(c,False)
        b=any(ban(c) for c in legal) or not any(all(any(look(c,v)==(s>0) for s,c in C) for C in cl) for v in (dict(zip(U,x)) for x in itertools.product((False,True),repeat=len(U))))
        assert a==b,'refute is wrong'; cmp[0]+=1; cmp[1]+=not a
    return a
K.refute=R
assert accepted(J); res={}
def t(kind,M,info):
    a=accepted(M); r=res.setdefault(kind,[0,0]); r[0]+=1; r[1]+=a
    if a and kind!='rule instance removed': print('ACCEPTED',kind,info)
jobs=[(p,j) for p in nodes for j in range(len(at(J,p)['list']))]
if len(jobs)>400: jobs=random.sample(jobs,400)
for p,j in jobs:
    r=at(J,p)['list'][j]; M=copy.deepcopy(J); del at(M,p)['list'][j]; t('witness type removed',M,(p,j))
    if 'known' not in r: M=copy.deepcopy(J); at(M,p)['list'][j]={'w':r['w'],'known':1}; t('false claim "already banned"',M,(p,j))
    if 'child' in r: M=copy.deepcopy(J); q=at(M,p)['list'][j]; q.pop('child'); q['proof']=[]; t('child removed',M,(p,j))
    if 'proof' in r: M=copy.deepcopy(J); at(M,p)['list'][j]['proof']=[]; t('all rule instances of a type removed',M,(p,j))
    for k,C in enumerate(r.get('proof',[])):
        M=copy.deepcopy(J); del at(M,p)['list'][j]['proof'][k]; t('rule instance removed',M,(p,j,k))
        for l,(s,c) in enumerate(C):
            if s>0: M=copy.deepcopy(J); del at(M,p)['list'][j]['proof'][k][l]; t('conclusion removed',M,(p,j,C,c))
got={k:tuple(v) for k,v in res.items()}
assert got=={'witness type removed':(128,0),'false claim "already banned"':(112,0),'all rule instances of a type removed':(102,0),'rule instance removed':(362,255),'conclusion removed':(594,0),'child removed':(10,0)},got
assert cmp[0]==110225,cmp
print('refute compared with enumeration:',cmp[0],'times,',cmp[1],'of them not refuted'); print({k:'%d tried, %d accepted'%tuple(v) for k,v in res.items()})
