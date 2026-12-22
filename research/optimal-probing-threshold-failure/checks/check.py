"""Standalone verifier. Standard library only. Shares no code with unroll.py."""
import json
import sys
from fractions import Fraction

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

# Channel path counts, denominator 1000 per step.
ROWS = [[2,497,497,2,2], [2,2,2,992,2], [2,2,2,2,992],
        [2,2,2,992,2], [2,2,2,2,992]]

def recompute(P=ROWS):
    p = [150,75,100,3,297]  # denominator 300
    C = range(5)
    require(all(sum(r)==1000 and min(r)>0 for r in P) and
            all(0<x<300 for x in p) and p[1]<p[2], 'invalid model')
    counts = {(1,c):r for c,r in enumerate(P)}
    for k in range(2,11):
        for c in C:
            counts[k,c] = [sum(P[c][j]*counts[k-1,j][i] for j in C) for i in C]
    # At layer t, next values have denominator D, current values have
    # denominator S. Enumerate a superset of the reachable state space.
    D = 1
    nxt = {}
    for t in reversed(range(10)):
        S = D * 2 * 100 * 300 * 1000**(t+1)
        cur = {}
        for h in (0,1):
            for e in range(4):
                for a in range(1,t+3):
                    def cont(charge, age, lag, last):
                        if t == 9:
                            return 0
                        b = min(e+h-charge,3)
                        return sum(w*nxt[b, age, lag, last, z]
                                   for z,w in enumerate(((99,1),(1,99))[h]))
                    if e >= 2:
                        actions = []
                        for i in C:
                            u = cont(1,a+1,1,i)
                            v = cont(2,a+1,1,i)
                            z = cont(2,1,1,i)
                            skip = a*S + 300*1000**(t+1)*u
                            send = 1000**(t+1)*((300-p[i])*(200*a*D+v)+p[i]*z)
                            actions.append((skip,send))
                    for k in range(1,min(t+1,a)+1):
                        for c in C:
                            wait = a*S + 300*1000**(t+1)*cont(0,a+1,k+1,c)
                            best = wait
                            if e >= 2:
                                probe,r = divmod(sum(m*min(x) for m,x in
                                                zip(counts[k,c],actions)),1000**k)
                                require(r==0,'scale mismatch')
                                best = min(probe,wait)
                                if (t,e,a,k,c,h)==(0,3,2,1,0,0):
                                    root = [wait,probe]+[x for pair in actions for x in pair]
                            cur[e,a,k,c,h] = best
        D,nxt = S,cur
    return [Fraction(x,D) for x in root]

def verify(data, P=ROWS):
    w,b,*q = recompute(P)
    expected = dict(wait=str(w),probe=str(b),
                    skip_send=[[str(x),str(y)] for x,y in zip(q[::2],q[1::2])])
    require(data==expected, 'root action costs differ')
    tail = Fraction(2*(2+10)+2,2**10)
    require(tail==Fraction(13,512),'tail')
    gaps = [('wait - probe',w-b,47304),
            ('skip - send at 1/4',q[2]-q[3],95742),
            ('send - skip at 1/3',q[5]-q[4],158513)]
    for label,gap,m in gaps:
        require(gap>tail, label+' is not above the tail')
    for label,gap,m in gaps:
        require(abs(100000*gap-m)<Fraction(1,2), label)
        print(label, 'rounds to', f'{m//100000}.{m%100000:05}', '> tail',tail)

if __name__=='__main__':
    try:
        with open(sys.argv[1] if len(sys.argv)>1 else 'certificate.json') as f:
            verify(json.load(f))
    except ValueError as error:
        sys.exit('REJECT: '+str(error))
    print('ACCEPT')
