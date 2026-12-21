"""Generate distance certificates or starter triples for residue nine."""
import json
import sys
sys.path.insert(0,'base/base')
from endpoints import positions

def data(tag):
    with open('cert/'+tag+'.json') as f:return json.load(f)

def tag(s):
    if s in [5,11]:return 'nine_'+('five' if s==5 else 'eleven')
    return 'nine_join'

def affine(d,n,P=300):
    """The nearest multiple of P encodes the slope, the remainder the intercept."""
    return d+(d+P//2)//P*(n-P)

def conf(R,n,h):
    (A,B,U,M),J,L=R['mid'][h]
    D,m=R['base']
    t=2*n+h
    u=t+U
    D=[(d+150)//300*n+(1+2*h)*((d+150)%300-150) for d in D]
    return u,t+A,3*t+B,M,[affine(j,n) for j in J],[[affine(d,n) for d in a] for a in L],D

def endpoint_changes(t4,b):
    if b%2==0:return [],[]
    return tuple([tuple(affine(d,t4,60) for d in a) for a in L] for L in data('end9')[str(b)])

def endrows(t):
    N=7*t+4
    if t==9:return [(9,N+11),(6,N+13),(7,N+9),(8,N+14),(5,N+7),(4,N+6),(3,N+5),(1,N+3),(2,N)]
    pos=[(a,min(b,2*t),b-a) for a,b in positions(t)]
    L,R=endpoint_changes(*divmod(t,4))
    for w in L:pos.remove(w)
    return [(d,N+a) for a,b,d in pos+R]

def midrow(j,u,X,Y,M):
    l=(j+u+M%2)%(2*u+1)
    m=3*u-l-j
    return (X+(m if M//2==2 else j),Y+(m if M//2==1 else l))

def middle(R,t):
    u,X,Y,M,J,L,D=conf(R,*divmod(t,2))
    return [midrow(j,u,X,Y,M) for j in range(2*u+1) if j not in J]+[(x,y) for x,y,z in L],D

special={
9:[(26,36),(32,34),(24,40),(14,45),(20,28),(17,43),(25,31),
   (22,29),(21,42),(18,37),(10,44),(13,39),(11,47)],
11:[(26,50),(25,55),(22,51),(21,54),(24,48),(27,44),(14,52),
    (12,53),(30,47),(38,40),(31,37),(32,35),(17,45),(29,34),
    (16,42),(19,41),(13,57)]}

def repeats(R,s):
    lengths=[a for a,L in R['tiles']]
    if len(lengths)==1:
        assert lengths==[s]
        return [1]
    x,y=lengths
    assert x==3 and y%3==1
    n=s%3
    assert y*n<=s
    return [(s-n*y)//3,n]

def colored(R,D,s,mult):
    m=R['base'][1]
    start=0
    for (length,rows),rep in zip(R['tiles'],repeats(R,s)):
        for _ in range(rep):
            for i,j,l,c in rows:
                yield (D[i],D[j],D[l],(start+c+m[i])*mult%s)
            start+=length
    assert start==s

def parts(t,s):
    v=18*t+9
    assert v%s==0 and s%3 and s>1
    if t in (2,3,5,7):
        step,L,W=data('small9')[str(v)]
        assert step==s
        return [(x,y) for x,y,z in L],W
    R=data(tag(s))
    if t in special:L,D=special[t],conf(R,*divmod(t,2))[-1]
    else:L,D=middle(R,t)
    return endrows(t)+L,list(colored(R,D,s,(1+2*(t%2))*pow(4,-1,s)))

def raw(v,s,L,W):
    q=v//3
    for x,y in L:yield 1,v,(0,x,x+y)
    # Each unused color at q is one short orbit under the prescribed shift.
    holes=set(range(s))
    for x,y,z,c in W:
        assert z==min(x+y,v-x-y)
        for d,i in [(x,c),(y,c+x),(z,c if x+y==z else c-z)]:
            if d==q:holes.remove(i%s)
        yield s,v//s,(c,c+x,c+x+y)
    for c in sorted(holes):yield s,q//s,(c,c+q,c+2*q)
