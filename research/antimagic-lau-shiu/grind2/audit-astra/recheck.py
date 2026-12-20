"""Reproduce the full stated graph sweeps with an independent evaluator.
Only use the submitted modules as sources of example outputs to test.
"""
from graph import verify, records, ROOT
from collections import Counter
import sys
from math import gcd

def candidate(a,b,m):
    if not (b<m<4*b and 4*b<=4+3*m):return False
    if a==2 and m+1==4*b:return False
    return ((m-b)//gcd(a,m-b))%2==1

def table(a,b,m):
    if not candidate(a,b,m):return 4
    if m%2==0 or b>=2900:return 3
    if b>=900:return None if a==4 and m+1==4*b else 3
    if b>25:return None
    if m+1!=4*b or a<=32 or b==3 and a<=128:return 3
    if b in [11,15,19,23]:return 3
    alts={3:([],[8]),5:([],[8]),7:([12,16,20],[]),9:([],[12,20]),
          13:([8],[]),17:([4,6],[]),21:([6],[8]),25:([],[6,8,12])}
    anymult,odd=alts[b]
    if any(a%d==0 for d in anymult) or any(a%(2*d)==d for d in odd):return 3
    return None

def grid(amax,bmax):
    for b in range(3,bmax+1,2):
        for a in range(2,amax+1,2):
            for m in range(2,4*b):
                if candidate(a,b,m):yield a,b,m

def direct():
    found=set()
    tally=Counter()
    for name in ['grid','extra','top','more','twentyfive','three','regular']:
        for a,b,m,rows in records(name):
            colors,t=verify(a,b,m,rows)
            key=a,b,m
            if name=='regular':
                assert key==(4,3,5) and colors==[394,396,406] and t==[406,406,396,394]
            else:
                assert key not in found and table(*key)==3
                found.add(key)
            tally[name]+=1
    assert tally==dict(grid=142,extra=106,top=34,more=42,twentyfive=15,three=6,regular=1)
    extras={(a,3,11) for a in range(48,129,16)}
    assert found-set(grid(32,25))==extras and len(found)==345
    print('Direct labellings',dict(tally))
    bad=[r.copy() for r in rows]
    def rejects(rs):
        try:verify(a,b,m,rs)
        except AssertionError:return
        raise RuntimeError('mutation accepted')
    rejects(rows[1:])
    bad[0][0],bad[1][0]=bad[1][0],bad[0][0]
    rejects(bad)
    bad[1][0]=bad[0][0]
    rejects(bad)
    for r in [0,True,100000]:
        bad[0][0]=r
        rejects(bad)
    print('Graph checker rejected 6 mutations')
    return found

def wide():
    found=direct()
    sys.path.insert(0,str(ROOT))
    import even, four, lifting, odd, mixed, variable, regular, book, relaxation, label
    tested=Counter()
    def test(name,a,b,m,arr,k=3):
        palette,types=verify(a,b,m,arr,k)
        tested[name]+=1
        return palette,types
    for a in range(2,81,2):
        for b in range(3,14,2):
            for m in range(2,11):
                test('four',a,b,m,four.four(a,b,m),4)
    for a in (96,128,160,224,256,320,352,384,1024):
        for b,m in [(3,2),(5,4),(13,51),(15,60)]:
            test('more four',a,b,m,four.four(a,b,m),4)
    for a,b,m in grid(128,7):
        if m%2==0:test('lift',a,b,m,lifting.lift(a,b,m))
    for b in range(9,40,2):
        for a in [2,4,6,8,10]+[24]*(b<31):
            for m in [2*((4*b+1)//6),2*b-2,2*b,4*b-2,4*b-4,2*b+8]:
                test('six choices',a,b,m,even.three(a,b,m))
    for a,b,m in grid(6,31):
        if b>=9 and m%2==0:test('even sweep',a,b,m,even.three(a,b,m))
    print('Even and four',tested)
    for b,m,d,e,_ in records('slab'):
        for h in [1+e,3+e,5+e]:
            test('slab',h*d,b,m,odd.three(h*d,b,m))
    print('Slab',tested['slab'])
    # Run every mixed record itself, including records hidden by earlier applicable ones.
    get=mixed.get
    arrays=list(records('mixed'))
    for rec in arrays:
        b,m,A,L,e,G,R=rec
        for h in [1+e,3+e,5+e]:
            mixed.get=lambda *args:rec
            test('mixed',h*A,b,m,mixed.three(h*A,b,m))
    mixed.get=get
    for h in (1,3,5,7,11):
        test('widths',8*h,3,11,variable.three(8*h))
    (reg,)=records('regular')
    for h in [3,5,11]:
        colors,t=test('regular',4*h,3,5,regular.repeat(3,reg[3],h))
        assert t==[h*(x-3)+3 for x in (406,406,396,394) for _ in range(h)]
        assert colors==[h*(x-3)+3 for x in (394,396,406)]
    for a in range(2,51,4):
        for m in range(max(a-1,3),64,2):test('book',a,1,m,book.four(a,m),4)
    for m in range(2,65,2):test('book',2,1,m,book.four(2,m),4)
    print('Combined sweeps',dict(tested))
    oddgrid=[k for k in grid(16,25) if k[2]%2]
    top=[k for k in grid(110,15) if k[2]==4*k[1]-1]
    assert (len(oddgrid),len(top))==(1233,232)
    for a,b,m in oddgrid+top+[(144,3,11),(2,27,37),(112,27,107),(112,35,139)]:
        verify(a,b,m,relaxation.rows(a,b,m),3,True)
    print('Relaxation checks',len(oddgrid),len(top),'and 4 more')
    # Actual dispatch on *all* grid candidates, plus wrong-side cases and gaps.
    counts=Counter()
    for a in range(2,129,2):
        for b in range(3,26 if a<=32 else 4,2):
            for m in range(2,4*b+2):
                case=(a,b,m)
                k,method=label.result(*case)
                assert k==table(*case),(case,k)
                if k==3:
                    if a<=32:counts['even' if m%2==0 else 'top' if m==4*b-1 else 'odd']+=1
                    K,rows=label.witness(*case)
                    assert K==k
                    test('grid dispatch',*case,rows)
    assert counts==dict(even=3648,top=123,odd=2357)
    print('Confirmed',counts,'and extended b=3')
    for case in [(2,3,7),(6,3,8),(8,5,6),(2,31,40),(8,3,11),(32,3,11),
                 (16,5,13),(8,15,59),(40,9,35),(12,15,19),(40,3,11),(48,3,11),(128,3,11),
                 (144,3,11),(2,25,35),(32,25,99),(8,21,27),(32,23,91),(96,11,43),(32,11,43),
                 (2,27,37),(2,3,6),(2,3,8),(6,9,11),(4,17,67)]:
        k=table(*case)
        assert label.result(*case)[0]==k
        K,rows=label.witness(*case,k is None or case==(4,17,67))
        colors,t=test('samples',*case,rows,K)
        if case[0:2]==(2,3):print(case,colors)
    for case in [(6,901,3603),(8,901,3603),(4,2901,11603),(2,901,1203),
                 (4,901,3603),(4,2897,11587),(2,899,1201)]:
        assert label.result(*case)[0]==table(*case)
    print('Final counts',dict(tested),sum(tested.values()))

if __name__=='__main__':wide()
