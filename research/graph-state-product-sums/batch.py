"""Additional sums. Python complex arithmetic just generates candidate integers.
The untrusted output is checked from scratch by verify_batch.py using only integers."""
from build import expansion, init, bits, para, signs, lc
from probe import orbit
from survey import rule
from pathlib import Path
from collections import Counter

def local_words(basis, g, a,b):
    # table of product Pauli masks yielding each syndrome
    table={0:(0,0)}
    for i,c in enumerate(basis):
        x=(1<<i if c!='Z' else 0)
        z=(1<<i if c!='X' else 0)
        s=(g[i] if x else 0)^z
        if s not in table:
            table.update({s^u:(x^v,z^w) for u,(v,w) in table.items()})
    for key in a,b:
        x,z=table[key]
        yield x|z,signs(g,x)*(-1j)**(x&z).bit_count()

def transform(basis, f):
    # expansion coefficients in the unnormalised local bases, times 2^m
    v=f.copy()
    for i,c in enumerate(basis):
        if c=='Z':continue
        j=1<<i
        for x in range(len(v)):
            if x&j:continue
            r,t=v[x],v[x+j]*(-1j if c=='Y' else 1)
            v[x]=r+t
            v[x+j]=r-t
    return v

def projections(g,p,q,a,b):
    m=max(len(w)-w.count('Z') for w in [p,q])
    f=[signs(g,x) for x in range(1<<len(g))]
    terms=[]
    first=list(local_words(p,g,a,b))
    for basis in p,q:
        pn=list(local_words(basis,g,a,b))
        basis_coeff=transform(basis,f)
        for x,c in enumerate(basis_coeff):
            if not c:continue
            if any((-1)**para(x&mask)*z!=(1 if basis==p else -1)*w
                  for (mask,z),(_,w) in zip(pn,first)):continue
            chars={'X':'+-','Z':'01','Y':'ij'}
            word=''.join(chars[t][(x>>i)&1] for i,t in enumerate(basis))
            terms.append((c*2**(1+m-len(basis)+basis.count('Z')),word))
    return 2**m,terms

vects={'0':(1,0),'1':(0,1),'+':(1,1),'-':(1,-1),'i':(1,1j),'j':(1,-1j)}
def undo(scale,terms,i,h):
    def one(c,w):
        out=''
        for j,d in enumerate(w):
            a,b=vects[d]
            if i==j:a,b=a-1j*b,b-1j*a
            elif h[i]>>j&1:b*=-1j
            d0=a or b
            out+=next(r for r,(u,v) in vects.items() if d0*u==a and d0*v==b)
            c*=d0
        return c,out
    return scale*(1-1j),[one(*t) for t in terms]

def via_graph(g,k):
    for ix,(h,path) in enumerate(orbit(g)):
        v=rule(h,k)
        if v:
            s,t,p,q=v
            scale=1
            terms=list(expansion(h,s,t,p,q))
            for i in reversed(path):
                scale,terms=undo(scale,terms,i,h)
                h=lc(h,i)
            return scale,terms
        if ix>=1000:break

def witness(g,d):
    n=len(g)
    for a in range(1,1<<n):
        if a.bit_count()!=d:continue
        m={0}
        for v in bits(a):m.update([q^(g[v]&~a) for q in m])
        if len(m)==1<<d:return ''.join(map(str,bits(a)))
    raise ValueError('no cut')

def gaussian(c):
    assert c==int(c.real)+int(c.imag)*1j
    return f'{int(c.real)},{int(c.imag)}'

def path_sum(g,path):
    # Subtract twice the component with two odd parities, leaving a sign flip.
    f=[signs(g,x) for x in range(1<<len(g))]
    terms=[]
    scale=1
    for i in range(0,len(path),3):
        basis=path[i]
        end=i+1==len(path)
        w=transform(basis,f)
        m=len(basis)-basis.count('Z')
        newscale=2**m
        terms=[(c*newscale,z) for c,z in terms]
        scale*=newscale
        for x,c in enumerate(w):
            if c and (end or (para(x&int(path[i+1])) and para(x&int(path[i+2])))):
                word=''.join({'Z':'01','X':'+-','Y':'ij'}[t][x>>j&1] for j,t in enumerate(basis))
                terms.append((c if end else 2*c,word))
                w[x]=-c
        if not end:
            # inverse change of basis, without division
            for j,t in enumerate(basis):
                if t=='Z': continue
                b=1<<j
                for x in range(len(w)):
                    if x&b:continue
                    a,c=w[x],w[x+b]
                    w[x],w[x+b]=a+c,(a-c)*(1j if t=='Y' else 1)
            f=w
    return scale,terms

def main():
    paths={int(k):p for k,*p in map(str.split,Path('paths.txt').read_text().splitlines()) if p!=['-']}
    pairs={}
    for line in Path('pairs.txt').read_text().splitlines():
        k,*args=line.split()
        if args!=['-']:pairs[int(k)]=(*args[:2],*map(int,args[2:]))
    counts=Counter()
    out=[]
    index=['class,n,cut_lower,old_upper,certified_upper,exact_by_cut']
    for line in Path('instances.txt').read_text().splitlines():
        k,n,e,s=line.split(maxsplit=3)
        k,n=int(k),int(n)
        g=init(n,s)
        if k in paths:ans=path_sum(g,paths[k])
        elif k in pairs:ans=projections(g,*pairs[k])
        else:ans=via_graph(g,n-int(e[-1]))
        if ans is None:
            print('skipped',k)
            continue
        scale,terms=ans
        cut=witness(g,int(e[0]))
        counts[n,e,len(terms)]+=1
        low,old=2**int(e[0]),2**int(e[-1])
        index.append(f'{k},{n},{low},{old},{len(terms)},{int(low==len(terms))}')
        out.append(f'{k} {cut} {gaussian(scale)} '+' '.join(f'{gaussian(c)},{w}' for c,w in terms))
    print(*sorted(counts.items()),sep='\n')
    Path('certificates/bounds.csv').write_text('\n'.join(index)+'\n')
    Path('certificates/batch.txt').write_text('\n'.join(out)+'\n')
if __name__=='__main__':main()
