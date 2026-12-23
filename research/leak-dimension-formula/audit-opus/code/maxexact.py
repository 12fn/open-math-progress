"""Direct exact test (definition of d(L), rational arithmetic) of d(L)=|E|+nu(L) on the models of maxcases.txt:
rigid missed sinks, (*) fails, whole model maximal. All leak sets L inside the upstream part (so every sink is missed)."""
import sys,re,itertools
src=open('ref_exact.py').read().split("if mode=='all'")[0]; sys.argv=['x','1','0','9']; exec(src)
bits=lambda x:[i for i in range(20) if int(x)>>i&1]; tot=0
for ln in open('maxcases.txt'):
    w,Es,I,O=re.search(r'\[W n=(\d+) E=(.*?)In=(\d+) Out=(\d+)\]',ln).groups()
    w=int(w); V=list(range(w)); E=[tuple(map(int,e.split('>'))) for e in Es.split()]; In=bits(I); Out=bits(O); k=0
    for m,CE,B,Ci,Co in re.findall(r'\{n=(\d+) E=(.*?)B=(.*?)In=(\d+) Out=(\d+)\}',ln):
        b=len(V); k+=1; V+=range(b,b+int(m))
        E+=[tuple(b+int(x) for x in e.split('>')) for e in CE.split()]
        E+=[(int(e.split('>')[0][1:]),b+int(e.split('>')[1])) for e in B.split()]
        In+=[b+x for x in bits(Ci)]; Out+=[b+x for x in bits(Co)]
    In=tuple(In); Out=tuple(Out); T=set(In)|set(Out); dV=dim(V,E,In,Out,tuple(V)); bad=[]
    Ls=[L for r in range(w+1) for L in itertools.combinations(range(w),r)]
    for L in Ls:
        d=dim(V,E,In,Out,L)
        if d!=len(E)+nu(V,E,T,L): bad.append((L,d))
    tot+=len(Ls)
    print('n=%d |E|=%d |T|=%d missed sinks %d, d(V)=%d maximal %s, leak sets tested %d, failures %s'%(len(V),len(E),len(T),k,dV,dV==len(E)+len(T),len(Ls),bad),flush=True)
print('total',tot)
