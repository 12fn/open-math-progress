"""Additional checks on the extension's verifiers. No edits to their files."""
import sys,os
from pathlib import Path
from tables import *
from flint import fmpq_mat
sys.path.insert(0,str(admin.resolve()))
def patch(file,pairs):
    code=(admin/file).read_text()
    for a,b in pairs:
        assert code.count(a)==1
        code=code.replace(a,b)
    env={'__file__':str(admin/file),'__name__':'audit','fmpq_mat':fmpq_mat}
    exec(compile(code,file,'exec'),env)
    return env
def extra():
    X=patch('geometry.py',[
        ('    pick=', '''    aug=[[r[3*i+j]-r[3*i+2] for i in range(n) for j in (0,1)]+[2-sum(r[2::3])] for r in edges]
    assert fmpq_mat(aug).rref()[1]==n-k
    ends=[[r[3*i+j]-r[3*i+2] for i in range(n) for j in (0,1)]+[-sum(r[2::3])] for r in cusps]
    print(n,'tetrahedra',k,'cusps',n-k,'edge rank with constants, adding one or both per cusp',fmpq_mat(aug+ends[::2]).rref()[1],fmpq_mat(aug+ends).rref()[1])
    pick='''),
        ('    rad=','    assert not A.det().contains(0)\n    rad=')])
    sn=X['snappy']
    for s in [example,*A,b]:
        M=sn.Manifold(build(decode(s)).snapPea())
        if s==b:
            def twist(p): return (1+sum(p[u]>p[v] for u in range(4) for v in range(u)))%2
            orient=build([(j+17*(i^twist(p)),p) for i in range(2) for j,p in decode(s)])
            assert orient.isOrientable()
            M=M.orientation_cover()
            s=orient.isoSig()
        assert M.triangulation_isosig(decorated=False)==s
        print(s,X['geometry'](M))
    Y=patch('samevolume.py',[
        ('    sh=', '''    assert M.triangulation_isosig(decorated=False)==s
    sh='''),
        ('        rows.append','        assert c==(2 if j<n else 0)\n        rows.append'),
        ('Kz=-','assert not Y.det().contains(0)\nKz=-')])
    assert Y['mult']==[[4,4,2,2,2,1,1]]*3 and len(Y['rows'])==60
    assert fmpq_mat(Y['rows']).rref()[1]==7
    assert all(not (v-w).contains(0) for i,v in enumerate(Y['box']) for z in Y['box'][:i] for w in Y['tri'](z))
    print('all peripheral constants exactly 0 in proposed system, 7 distinct classes, rational augmented rank 7')
def stars():
    os.chdir('paper')
    sys.path.insert(0,'.')
    sys.argv=['ext_nonor.py','86900']
    import ext_nonor as q
    cases=[ [H.get((F//4,F%4)) for F in range(4*n)] for n,H in q.stars() ]
    for g in (cases,[x for x in cases if not q.reverses(x)]):
        print('ext_nonor stars',len(g),'codes',len({q.check.normal(x,q.check.parts(x)[0][0]) for x in g}))
if __name__=='__main__':
    extra()
    stars()
