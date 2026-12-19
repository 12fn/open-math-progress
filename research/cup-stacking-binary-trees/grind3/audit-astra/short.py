"""Force the three precise Section 7 chains including the new X leaves."""
import targets as t
from local import dep

class Saving(t.Board):
    def __init__(self,h):
        super().__init__(h)
        self.moves=[]
    def jump(self,a,b):
        super().jump(a,b)
        self.moves.append((a,b))

def forced(h,d):
    sink=1<<d
    board=Saving(h)
    # Solve the left child using an independent full solution (for (16,16),
    # recursively replay the very same short chain in the left child).
    if (h,d)==(16,16):
        inner=forced(15,15)
        board.install(2,inner)
    else:
        subtree=Saving(h-1)
        t.solution(h-1,d-1,sink//2,subtree)
        board.install(2,subtree.moves)
    m,c=h-1,d+1
    for _ in range(2):
        s=t.OLD[m+c,4][0]
        pos,ms=t.old_band(m+c,4)
        for root in t.descendants(3,m-s):
            board.install(root,ms)
            for x in pos:
                board.jump(t.embed(x,root),sink)
        m-=4
    def host(v):
        if v==1:
            return sink
        if v==1<<(c-1):
            return 1
        return v+((3-(1<<c))<<(dep(v)-c))
    for x,y in t.EXTRA[m,1,c]:
        board.jump(host(x),host(y))
    assert board.n==(2<<h)-2 and board.pos[sink]==board.n+1
    print(h,d,'X',m,c,'moves',board.n)
    return board.moves

if __name__=='__main__':
    t.init()
    forced(16,16)
    forced(16,15)
