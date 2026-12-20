"""Test the statements of the paper literally, for every board with 2 <= n <= m <= M (default 60).
Wide boards: every pattern prince at its own distance from some square of the board stands on the board (Section 3).
Nearly square boards, K >= 8: the missing princes, the corner distances, the repairs and the bounds (Section 4)."""
import sys
def pattern(K,x,top):
    for i in range(top):
        yield 'A',i,3*i+1,K-1,x+i
        yield 'B',i,3*i+2,K,x+i+1
        if i: yield 'C',i,3*i,K-(i+1)%2,x-1-i
def main(M):
    wide=near=0
    for n in range(2,M+1):
        K=(n+1)//2; eps=2*K-n
        for m in range(n,M+1):
            if not (m>=2*K+4 or K>=8): continue
            D=m+n-2; isw=m>=2*K+4; x=m//2 if isw else (m-1)//2; t=m+K-3*x
            put={}; lost={}
            for f,i,l,a,b in pattern(K,x,D+2):
                cells=[(r,c) for r in range(n) for c in range(m) if abs(a-r)+abs(b-c)==l] if l<=2*D else []
                if not cells: continue
                if 0<=b<m: assert l not in put; put[l]=(a,b)
                else:
                    assert not isw,(m,n,f,i); lost[f,i]=cells
            assert len(set(put.values()))==len(put)
            if not isw:
                assert max(put)<D-(t+2),(m,n)
                for (f,i),cells in lost.items():
                    if f=='B': assert m==n and n%2==1 and cells==[(0,0)] and t==2; put[D-2]=(n-1,m-3); continue
                    assert f=='C'; j=i-x; s=(i+1)%2; assert j in (0,1)
                    for r,c in cells:
                        if r<K: assert r+m-1-c==t-2*j-s; l,v=D-(t+2-4*j-s),(n-1,2-2*j)
                        else: assert n-1-r+m-1-c==t-eps-2*j-1+s; l,v=D-(t+1-4*j+s),(0,2-2*j+eps)
                        assert l<=D and abs(v[0]-r)+abs(v[1]-c)==l and put.get(l,v)==v; put[l]=v
                assert len(set(put.values()))==len(put) and max(put)<=D
            got={(r,c) for l,(a,b) in put.items() for r in range(n) for c in (b-l+abs(a-r),b+l-abs(a-r)) if abs(a-r)<=l and 0<=c<m}
            assert len(got)==m*n,(m,n)
            wide+=isw; near+=not isw
    print(f"paper claims hold: {wide} wide boards, {near} nearly square boards, m <= {M}")
main(int(sys.argv[1]) if len(sys.argv)>1 else 60)
