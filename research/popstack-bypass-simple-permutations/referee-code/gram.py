import sys,itertools,re
sys.argv=['x','1']
exec(open('ind.py').read().split("N=int(sys.argv[1])")[0])
# encode letters: l' -> P, l'' -> Q
def enc(L): return ''.join({"l'":'P',"l''":'Q'}.get(c,c) for c in L)
sm=lambda v: all(v[i]!=v[i+1] for i in range(len(v)-1))
def inC(v): return len(v)>0 and sm(v) and v[0]!='b' and v[-1]!='b' and set(v)<=set('lab')
def inC0(v): return sm(v) and (v=='' or (v[0]!='a' and v[-1]!='b')) and set(v)<=set('lab')
def inW(w):
    if w[0]!='n': return False
    i=1; toks=[]
    n=len(w)
    while i<n:
        c=w[i]
        if c in 'lb': toks.append(c); i+=1
        elif c=='d':
            j=w.find('P',i)
            if j<0: return False
            v=w[i+1:j]
            if not(v.endswith('b') and inC0(v[:-1])): return False
            toks.append('D'); i=j+1
        elif c=='u':
            ks=[k for k in range(i,n) if w[k] in 'PQ']
            if not ks: return False
            j=ks[0]
            v=w[i+1:j]
            if not(v=='' or (v.endswith('b') and inC(v[:-1]))): return False
            toks.append(('U' if w[j]=='P' else 'F')+('0' if v=='' else '1')+v); i=j+1
        elif c=='P': toks.append('P'); i+=1
        else: return False
    # shape
    s=''.join(t[0] for t in toks)
    if not re.fullmatch(r'([lbD]*U)*[lbD]*(UP|F)',s): return False
    if 'll' in s or 'bb' in s: return False
    if s[0]=='b': return False
    if len(toks)==1 or (len(toks)==2 and s=='UP'):
        pass
    if s=='F':
        t=toks[0]
        if t=='F0': return False
        if re.fullmatch(r'F1(ab)*ab',t): return False
    return True
import itertools
for n in range(3,10):
    simp=set();allw=set()
    for p in itertools.permutations(range(1,n+1)):
        c=canon(p)
        if c is None: continue
        w=enc(c[0]); allw.add(w)
        if is_simple(p): simp.add(w)
    inw={w for w in allw if inW(w)}
    # also count all W_n words over alphabet independent of sortable set
    cntW=sum(1 for t in itertools.product('nduablPQ',repeat=n) if inW(''.join(t))) if n<=8 else None
    print(n,len(simp),len(inw),simp==inw,cntW)
