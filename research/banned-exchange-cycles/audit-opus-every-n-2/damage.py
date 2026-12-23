"""Damage a nested certificate, compare the verdicts of tree.py (referee) and check_tree6.py (author, copied to AUTHDIR).
usage: damage.py FILE.json CLAUSE_BINARY AUTHDIR SAMPLE(0 = all places) """
import sys,json,copy,random,functools,os,tempfile,subprocess,collections
sys.path.insert(0,sys.argv[3])
import check_tree6 as K, tree
K.clause_ok=functools.lru_cache(None)(K.clause_ok); random.seed(1)
J=json.load(open(sys.argv[1])); BIN=sys.argv[2]; N=int(sys.argv[4])
memo={}
class R:                                  # clause program behind a cache
    returncode=0; stderr=''
def run(cmd,input,**k):
    L=input.splitlines(); new=[l for l in dict.fromkeys(L) if l not in memo]
    if new:
        o=real([BIN],input='\n'.join(new)+'\n',capture_output=True,text=True).stdout.split(); assert len(o)==len(new); memo.update(zip(new,o))
    r=R(); r.stdout='\n'.join(memo[l] for l in L); return r
real=subprocess.run; tree.subprocess=type('m',(),{'run':staticmethod(run)})
def mine(M):
    try: tree.check(None,BIN,True,(M,[M['tree']],1)); return True
    except (tree.Bad,KeyError,ValueError): return False
def his(M):
    f=tempfile.NamedTemporaryFile('w',suffix='.json',delete=False); json.dump(M,f); f.close()
    try: K.main(f.name,1); return True
    except (AssertionError,KeyError,ValueError,StopIteration): return False
    finally: os.unlink(f.name)
nodes=[]
def walk(T,p):
    nodes.append(p)
    for j,r in enumerate(T.get('list',[])):
        if 'child' in r: walk(r['child'],p+[j])
walk(J['tree'],[])
def at(M,p):
    T=M['tree']
    for j in p: T=T['list'][j]['child']
    return T
print('undamaged: mine',mine(J),'author',his(J),flush=True)
jobs=[(p,j) for p in nodes for j in range(len(at(J,p).get('list',[])))]; root=[x for x in jobs if x[0]==[]]
if N and len(jobs)>N: jobs=root[:N//3]+random.sample([x for x in jobs if x[0]],min(N-len(root[:N//3]),sum(1 for x in jobs if x[0])))
res=collections.Counter(); diff=[]
def t(kind,p,f):
    M=copy.deepcopy(J); 
    if f(at(M,p)) is False: return
    a,b=mine(M),his(M); res[kind,a,b]+=1
    if a!=b: diff.append((kind,p))
for p,j in jobs:
    r=at(J,p)['list'][j]; tag=' (root)' if p==[] else ''
    t('type removed'+tag,p,lambda T:T['list'].pop(j) and None)
    if 'known' not in r:
        def f(T): q=T['list'][j]; [q.pop(k,None) for k in('proof','child','new','drop','kid','K')]; q['known']=1
        t('false "already banned"',p,f)
    if 'child' in r:
        def f(T): q=T['list'][j]; q.pop('child'); q.pop('K',None); q['proof']=[]
        t('child removed',p,f)
        def f(T): T['list'][j]['child']=copy.deepcopy(J['tree'])
        t('child replaced by the root',p,f)
        def f(T): T['list'].insert(0,T['list'].pop(j)) if j else None
        if j: t('child moved to the front (order of the bans)',p,f)
    if r.get('proof'):
        def f(T): T['list'][j]['proof']=[]
        t('all rule instances removed',p,f)
        for k in random.sample(range(len(r['proof'])),min(2,len(r['proof']))):
            C=r['proof'][k]; pos=[l for l,(s,c) in enumerate(C) if s>0]; neg=[l for l,(s,c) in enumerate(C) if s<0]
            if pos:
                l=random.choice(pos); t('conclusion removed',p,lambda T:T['list'][j]['proof'][k].pop(l) and None)
                def f(T): q=T['list'][j]['proof'][k]; q[l][0]=-1; q[neg[0]][0]=1
                t('premise and conclusion swapped',p,f)
    if len(at(J,p)['list'])>j+1 and 'proof' in r:
        o=[x for x in range(len(at(J,p)['list'])) if x!=j and 'proof' in at(J,p)['list'][x]]
        if o:
            m=random.choice(o)
            def f(T): L=T['list']; L[j]['w'],L[m]['w']=L[m]['w'],L[j]['w']
            t('banned patterns of two types swapped',p,f)
for (k,a,b),n in sorted(res.items()): print('%-48s mine %-8s author %-8s %d'%(k,'ACCEPT' if a else 'reject','ACCEPT' if b else 'reject',n))
print('disagreements',len(diff),diff[:5])
