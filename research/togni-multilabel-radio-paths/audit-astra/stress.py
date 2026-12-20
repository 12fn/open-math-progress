#!/usr/bin/env python3
"""Adversarial finite checks on the bridge between the algebra and the boxes."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from boundary import CLAIM, path, parse, packings
from summarize import require, witness

HERE = Path(__file__).resolve().parent


def k3_table():
    # Check the numerical row of the section 1 table, not Theorem A.
    # For a radius-2 diamond integrate cross-section width 4-2|t| up to 2-y.
    weights = [8, 7, 4, 1]
    p,q,phi = parse(path(3).read_bytes(),3,weights)
    seen=set()
    count=0
    for board in packings(3,4):
        a,b=board&4095,board>>4
        v=sum(t for y,t in enumerate(weights) if board>>(12+y)&1)
        require(phi[a]+q*v<=p+phi[b] and v<=8,board)
        seen.add(a)
        count+=1
    require((p,q,len(seen),count,max(phi.values())-min(phi.values()))==(3,1,23,51,5)
            and seen==set(phi), 'k3 table')
    print('k=3 numerical table PASS (23 states, 51 boards)')


def exercise(k):
    c,p,q,spread,wmax = CLAIM[k]
    r=k//2
    R=c+r
    s=2*r*(r+1)+1
    rate=F(p,q)
    omega=R-rate
    margin=2*omega-k+1
    cb=k*(wmax-rate)+F(spread,q)
    # A row at vertical offset d has exactly 2(r-|d|)+1 cells.
    weights=[sum(2*(r-abs(d))+1 for d in range(-r,r+1) if y+d<c) for y in range(R)]
    _,_,phi=parse(path(k).read_bytes(),k,weights)

    def ball(i,y):
        return {(a,b) for a in range(i-r,i+r+1) for b in range(y-r,y+r+1)
                if abs(a-i)+abs(b-y)<=r}

    def edges(n,h):
        bx=set(product(range(-r,n+r), range(-r,h+r)))
        bot={(x,y) for x,y in bx if y<c}
        top={(x,y) for x,y in bx if y>=h-c}
        require(len(bx)==(n+k)*(h+k) and len(bot)==len(top)==(n+k)*R, (n,h))
        require(len(bot & top)==(n+k)*max(0,2*c-h), (h,c))
        return bx,bot,top

    for h in (s-1,2*c-1,2*c,2*c+1,2*s-1):
        n=k
        bx,bot,top=edges(n,h)
        for x in [0,n-1]:
            for y in range(h):
                cells=ball(x,y)
                require(cells<=bx and len(cells)==s, (x,y))
                for strip,t in [(bot,y),(top,h-1-y)]:
                    require(len(cells&strip)==(weights[t] if t<R else 0), (x,y,t))

    def side(cols, observed):
        n=len(cols)
        masks=[sum(1<<y for y in col if y<R) for col in cols]
        weights_per=[sum(weights[y] for y in col if y<R) for col in cols]
        require(sum(weights_per)==observed, (observed,cols))
        def pot(j):
            return phi[sum(masks[j+t]<<(R*t) for t in range(k))]
        slack=[pot(i-k+1)-pot(i-k)+p-q*weights_per[i] for i in range(k,n)]
        require(all(d>=0 for d in slack),slack)
        require(q*(observed-sum(weights_per[:k]))==
                p*(n-k)+pot(n-k)-pot(0)-sum(slack), 'telescope')
        require(observed<=rate*n+cb-F(sum(slack),q),'lemma')
        # Pad k empty columns, then check all k+n cyclic transitions.
        cyc=[0]*k+masks+[0]*k
        states=[phi[sum(cyc[j+t]<<(R*t) for t in range(k))] for j in range(n+k+1)]
        sl=[b-a+p-q*v for a,b,v in zip(states,states[1:],weights_per+[0]*k)]
        require(min(sl)>=0 and states[0]==states[-1] and
                sum(sl)==p*(n+k)-q*observed,'padded walk')

    tested=0
    for m in (2,3,4):
        h=s*m-1
        row=(HERE/f'v{k}{m}.txt').read_text().splitlines()[-1].split()
        require(row[2:4]==[str(h),'max'],row)
        data=[list(map(int,col.split(','))) for col in row[6:]]
        E=k*(h+k-2*R)+2*cb
        threshold=(104*m+223 if k==4 else 600*m+2268)
        require((threshold-1)*margin==E<threshold*margin, (k,m,E))
        for n in range(k,len(data)+1):
            cols=data[:n]
            witness(k,m,cols,h)
            bx,bot,top=edges(n,h)
            cells=set().union(*(ball(i,y) for i,col in enumerate(cols) for y in col))
            require(len(cells)==s*m*n and cells<=bx and not bot&top,'disjointness')
            side(cols,len(cells&bot))
            side([[h-1-y for y in col] for col in cols],len(cells&top))
            rhs=len(bx)-2*(len(bot)-rate*n-cb)
            require(len(cells)<=rhs==n*(h+k-2*omega)+E, (n,m,E))
            require(len(cells)<=(n+k)*(s*m-margin), 'stronger padded bound')
            tested+=1
        if m==2:
            full=[x for x in range(r,n-r)
                  if all((x,y) in cells for y in range(-r,c))]
            require(full, 'no pointwise example')
            print(f'k={k} m=2 n={n} H={h} fully covered interior Bot slices x={full}')
            # Negative-denominator stress case for the *generic* statement.
            # p=0, q=-1, phi=0 passes (1) for nonnegative weights.
            if k==6:
                bad_E=k*(h+k-2*R)+2*k*wmax
                bad_margin=2*R-k+1
                require(n*bad_margin>bad_E and witness(k,m,cols,h)==48,'sign example')
                print(f'  If q=-1 allowed, false exclusion at {n}*{bad_margin}>{bad_E}')
    # Test the explicit upper family, including the very short lengths.
    d=k+1
    minima=[min((a*d)%s, s-(a*d)%s) for a in range(1,k+1)]
    require(all(b>=k+1-a for a,b in enumerate(minima,1)) and s>=k+1,'residues')
    for m in (1,2,3,5):
        cols=[[s*j+(d*i)%s for j in range(m)] for i in range(2*s)]
        witness(k,m,cols,m*s)
        first=next(i+1 for i,col in enumerate(cols) if max(col)==s*m-1)
        require(first==k+2 and max(cols[0])==s*(m-1),'span onset')
    print(f'k={k} PASS {tested} prefixes, E(m=2)={k*(2*s-1+k-2*R)+2*cb}, '
          f'residue minima {minima}, first full construction span n={first}')


if __name__=='__main__':
    k3_table()
    for k in (4,6):
        exercise(k)
