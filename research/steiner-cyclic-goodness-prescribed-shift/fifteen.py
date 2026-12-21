"""Generate distance certificates for residue fifteen."""
import nine as f

def params(s):
    suffix={5:'five',11:'eleven',17:'seventeen',7:'seven'}.get(s,'join')
    return f.data('fifteen_'+suffix)

def pool(R,t):
    return [f.affine(d,t,600) for d in R['base'][0]]

def ep(mode,a,b):
    runs,extra=f.data('complete'+str(mode))[1][b]
    return [[[f.affine(d,a,50) for d in w] for w in L] for L in (runs,extra)]

special={
    9:[(13,16,3),(15,17,5),(7,14,7),(6,12,6),(3,11,8),(1,5,4),(2,4,2)],
    10:[(16,17,8),(8,15,7),(14,18,9),(13,19,6),(7,12,5),(3,6,3),(1,5,4),(2,4,2)],
    11:[(15,20,10),(14,19,5),(17,21,7),(9,18,9),(8,16,8),(7,13,6),
        (3,6,3),(1,5,4),(2,4,2)]}

def mid(mode,n,h):
    (A,B,E,M),J,L=f.data('complete'+str(mode))[0][h]
    t=2*n+h
    return t+E,t+A,3*t+B,M,[f.affine(j,n) for j in J],[[f.affine(d,n) for d in w] for w in L]

def ordinary(mode,t):
    N=7*t+7
    if mode==0 and t in special:
        runs,extra=[],special[t]
    else:
        runs,extra=ep(mode,*divmod(t,4))
    L=[(y-x-2*i,N+x+i) for x,y,l in runs for i in range(l)]
    L.extend((d,N+x) for x,y,d in extra)
    u,X,Y,M,J,P=mid(mode,*divmod(t,2))
    L.extend(f.midrow(j,u,X,Y,M) for j in range(2*u+1) if j not in J)
    L.extend((x,y) for x,y,z in P)
    return L

def parts(t,s):
    v=18*t+15
    assert v%s==0 and s%3 and s>1
    if t<8:
        step,L,W=f.data('small15')[f'{v},{s}']
        assert s==step
        return [(x,y) for x,y,z in L],W
    R=params(s)
    D=pool(R,t)
    return ordinary(int(s==11),t),list(f.colored(R,D,s,pow(6,-1,s)))
