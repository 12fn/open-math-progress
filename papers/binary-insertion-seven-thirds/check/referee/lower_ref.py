# The finite facts (F1) to (F4) again, and squares in long prefixes of the two source words. Needs numpy.
def need(ok,what=""):
    if not ok: raise SystemExit("CHECK FAILED "+str(what))
T=[l.strip() for l in open('../blocks.txt')]
def fix(f,n):
    w='0'
    while len(w)<n: w=''.join(f[c] for c in w)
    return w
CFG={'I':({'0':'012','1':'02','2':'1'},T[:3],9,14,48),'S':({'0':'001','1':'00111'},T[3:],18,39,120)}
def factors(f,k):
    # direct closure: start from set of k-factors of a long iterate, then verify closure
    w=fix(f,20000); S={w[i:i+k] for i in range(len(w)-k+1)}
    for s in list(S):
        im=''.join(f[c] for c in s)
        for i in range(len(im)-k+1): need(im[i:i+k] in S,'closure')
    return S
for mode,(f,t,k,r,C) in CFG.items():
    print('==',mode,'runs',[len(x) for x in t],'bits',[sum(1 if c=='3' else int(c) for c in x) for x in t],'threes',[x.count('3') for x in t],
      'no 33',all('33' not in x for x in t),'ends',[(x[0],x[-1]) for x in t])
    S=factors(f,k); print('factors',len(S))
    w=fix(f,200000)
    if mode=='S':
        sq=[(s,e) for s in S for e in (2,4,6,8) if s[:e]==s[e:2*e]]; print('even squares of small root',sq)
        # direct test on long prefix for all even roots
        import numpy as np
        a=np.frombuffer(w.encode(),dtype=np.uint8)[:100000]; mxr=0
        for e in range(2,6000,2):
            d=np.flatnonzero(a[:-e]!=a[e:]); g=np.diff(np.concatenate(([-1],d,[len(a)-e]))).max()-1; need(g<e,(e,g))
        print('no even-root square, roots<6000 in prefix 1e5; excess',{c:w.count(c) for c in '01'})
    else:
        import numpy as np
        a=np.frombuffer(w.encode(),dtype=np.uint8)[:100000]
        for e in range(1,3000):
            d=np.flatnonzero(a[:-e]!=a[e:]); g=np.diff(np.concatenate(([-1],d,[len(a)-e]))).max()-1; need(g<e,(e,g))
        x=w.replace('1',''); need('00' not in x and '22' not in x,'alternation'); print('squarefree prefix; 0/2 alternate')
    ctx={}; mn=10**9; mxbits=0
    for s in S:
        R=''.join(t[int(c)] for c in s); lab=[(int(c)%2,i) for c in s for i in range(len(t[int(c)]))]
        inner=''.join(t[int(c)] for c in s[1:-1]); ib=sum(1 if c=='3' else int(c) for c in inner); mn=min(mn,ib)
        need(ib>7*C and len(inner)>2*r+1,s)
        for i in range(len(R)-2*r):
            x=R[i:i+2*r+1]; ctx.setdefault(x,set()).add(lab[i+r])
            b=sum(1 if c in '13' else 2 for c in x)+(x.count('3') if mode=='I' else 1); mxbits=max(mxbits,b)
    X=list(ctx); print('contexts',len(X),'labels',len(set().union(*ctx.values())),'min interior',mn,'max window bits',mxbits,'<=C',mxbits<=C)
    need(mxbits<=C,'window')
    amb=[x for x in X if len(ctx[x])>1]; bad=0; mind=99
    for i,x in enumerate(X):
        for y in X[:i]:
            if ctx[x]==ctx[y] and len(ctx[x])==1: continue
            if mode=='I': d=sum({p,q}=={'1','2'} for p,q in zip(x,y)); 
            else: d=sum((p=='2')!=(q=='2') for p,q in zip(x,y))
            mind=min(mind,d)
    need(not sq if mode=='S' else True,'square'); need(not amb and mind>=(1 if mode=='I' else 2),'separation'); print('ambiguous',len(amb),'min separation between different labels',mind)
