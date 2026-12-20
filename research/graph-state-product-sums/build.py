"""Construct real product decompositions by a parity update, with optional LC moves."""
from targets import TARGETS
from pathlib import Path
from probe import bits,init,lc,pairs

# (support of s, support of t, free sites in correction, free sites after flip)
choices={19:('0','1','24','015'),586:('26','07','138','02467'),3718:('06','48','127','03468')}
def mask(s):return sum(1<<int(i) for i in s)
def para(x):return x.bit_count()%2
def signs(g,x):return (-1)**sum((x>>i)&(x>>j)&1 for i,j in pairs(g))
def expansion(g,s,t,p,q):
    # base bit string is zero at all free sites, where remaining phase is linear.
    def flip(y):return (-1)**(para(y&s)*para(y&t))
    for free,main in [(q,True),(p,False)]:
        for x in range(1<<len(g)):
            if x&free or (not main and flip(x)==1):continue
            def val(y):return signs(g,y)*(flip(y) if main else 2)
            c=val(x)
            yield c,''.join(('+' if val(x^1<<i)==c else '-') if free>>i&1
                            else str((x>>i)&1) for i in range(len(g)))

def cut(g):
    n=len(g)
    for a in range(1,1<<n):
        if a.bit_count()!=n//2:continue
        v={0}
        for i in bits(a):
            v.update([u^(g[i]&~a) for u in v])
        if len(v)==1<<(n//2):return ''.join(map(str,bits(a)))

single={586:('0','1','346','0157'),3718:('0','1','358','0179')}

def write(k,g,spec,suffix):
    terms=list(expansion(g,*map(mask,spec)))
    print(k,spec,len(terms),cut(g))
    Path(f'certificates/{k}{suffix}.txt').write_text(''.join(f'{c:2} {w}\n' for c,w in terms))

if __name__=='__main__':
    for k,(n,e,s)in TARGETS.items():
        g=init(n,s)
        write(k,g,choices[k],'')
        if k in single:write(k,g,single[k],'-single')
