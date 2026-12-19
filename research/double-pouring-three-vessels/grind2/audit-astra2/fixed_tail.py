"""Check every early-reversal interval for fixed.py. No certificate data."""
from fixed import check,reachable
seen=0

def check_ranges(N,step,l,x,lo,hi,r,k,m,j,V):
    # A grid tie additionally needs an attainable prefix.
    start=lo+(r-lo)%step
    if start>hi:return
    last=(hi-start)//step
    # Each value A+B*t is represented by (A,B). Work with the
    # index t of the point in the grid starting at 'start'.
    def visit(left,right,depth,state):
        global seen
        seen+=1
        for i in range(3):
            A,B=state[i]
            C,D=state[i-1]
            E=state[i-2]
            # Sort the two affine functions by slope.
            if B>D:
                A,C=C,A
                B,D=D,B
            # C+D*t is the steeper. Test for equality on this grid.
            if B==D:
                assert A!=C
                switch=left if C>A else right+1
            else:
                q,rem=divmod(A-C,D-B)
                if not rem and left<=q<=right:
                    w=(V-start)//step-q
                    assert not reachable(k,m,j,w),(l,x,k,m,j,V,w)
                    # The inadmissible point can be discarded.
                    if q>left and depth:
                        visit(left,q-1,depth-1,((C+C,D+D),(A-C,B-D),E))
                    if q<right and depth:
                        visit(q+1,right,depth-1,((A+A,B+B),(C-A,D-B),E))
                    continue
                switch=q+1
            if depth:
                if switch<=right:
                    visit(max(left,switch),right,depth-1,((A+A,B+B),(C-A,D-B),E))
                if switch>left:
                    visit(left,min(right,switch-1),depth-1,((C+C,D+D),(A-C,B-D),E))
    visit(0,last,l-1,((x-start,-step),(2*start,2*step),(N-x-start,-step)))

if __name__=='__main__':
    assert __debug__
    n=1410356560713728
    assert n==2048*688650664411
    rows=sorted(set(check(n,512,14874854351257,48)))
    for row in rows:
        check_ranges(n,512,*row)
    print('Passed',len(rows),'distinct early-reversal tests through length',max(rows)[0],'on',seen,'nodes')
    print('48-safe:',512,14874854351257,n-512-14874854351257)
