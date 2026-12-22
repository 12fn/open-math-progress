"""Run from this directory with python3 -B check.py."""
from fractions import Fraction as F
from arrays import mirror
from uniform import uniform, stack
from triangular import triangular
from mixed import mixed
from stripcheck import check_strip

def check():
    for title,x,y,k,border in [
        ('singleton',[],[],1,2),
        ('illustration',[4],[4],1,2),
        ('contact',[3,3],[3,3],1,2),
        ('overlap',[F(10,3)]*2,[F(13,4)]*2,1,3),
        ('unequal',[3,F(7,2),4],[5,3],1,F(5,4)),
        ('corridors',[F(7,2),4],[F(15,4),F(7,2)],F(3,2),3),
        ('long run',[6,7],[6,6],4,4)
    ]:
        margin=max(border,k+1)
        a,order=mirror(x,y,k,(margin,)*4)
        print(title,a,'checked local words',a.verify(order),flush=True)
        if margin!=border:
            trim,_=mirror(x,y,k,(border,)*4)
            trim.verify_tables(a.tables)
            print(title,'trimmed',trim,'restriction checked')
    for title,x,k in [('short gap',[F(5,2)],1),('angle',[],F(1,2))]:
        a,_=mirror(x,[],k,(2 if x else 3,)*4)
        assert a.impossible({e:1 for e in a.bits})
        print(title,a,'all plus UNSAT',flush=True)

    for k,s in [(1,2),(1,0),(1,F(1,2)),(2,F(5,4)),(2,-F(1,2))]:
        a=uniform(3,3,s,k)
        print('uniform',k,s,a,'layers',max(map(len,a.cells)),'words',a.verify(stack))
    for l,r in [(1,3),(2,3),(6,3),(4,5),(1,2)]:
        a,order,signs=triangular(l,r)
        if r>=3:
            print('triangle',l,r,a,'words',a.verify(order))
        else:
            assert a.impossible(signs)
            print('triangle',l,r,a,'cycle UNSAT')

    for rows,k in [(['++-','-++','+-+'],1),(['+++','---','+++'],1),
                   (['++-+','-++-','+-+-','-+-+'],F(3,2)),
                   (['+-++','-+--','+-+-','-+-+'],1)]:
        a,order=mixed(rows,k)
        print('mixed',rows,k,a,'layers',max(map(len,a.cells)),'words',a.verify(order))

    check_strip()

if __name__=='__main__':
    check()
