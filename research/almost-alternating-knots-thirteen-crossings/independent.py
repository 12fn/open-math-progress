"""Independent endpoint and input checks via Regina and (for the two targets) SnapPy."""
import json,sys,regina as R
targets={'12n_370','12n_488'}
def validate(original,final,X):
    A=R.Link.fromPD(original)
    B=R.Link.fromPD(final)
    if B.countComponents()!=1 or B.size()!=len(final) or B.isAlternating():raise ValueError('diagram')
    if A.jones()!=B.jones():raise ValueError('Jones mismatch')
    if len(X)==1:
        good=[]
        for i in range(B.size()):
            B.change(B.crossing(i))
            if B.isAlternating():good.append(i)
            B.change(B.crossing(i))
        if good!=X:raise ValueError('dealternator mismatch')
    for i in X:B.change(B.crossing(i))
    if not B.isAlternating():raise ValueError('switches')
    return R.Link.fromPD(final).dt()
def topology(p,q):
    import snappy
    M,N=[snappy.Link(r).exterior() for r in (p,q)]
    isoms=M.is_isometric_to(N,return_isometries=True)
    # require positive orientation and extension across the prescribed filling
    if not any(f.extends_to_link() and f.cusp_maps()[0].det()==1 for f in isoms):
        raise ValueError('no extending oriented isometry')
    return [str(f) for f in isoms]
if __name__=='__main__':
    rows=json.load(open('rows.json'))
    with open('jones.json','w') as out:
        J={}
        for k,(_,_,p) in rows.items():
            A=R.Link.fromPD(p)
            j=A.jones()
            a,b=j.minExp(),j.maxExp()
            if A.countComponents()!=1 or b-a>=2*len(p):raise ValueError(k)
            J[k]=[a,[int(str(j[i])) for i in range(a,b+1,2)]]
        json.dump(J,out)
    confirmations=0
    with open('dt.tsv','w') as out:
        for k,q,X in map(json.loads,open('ends.jsonl')):
            p=rows[k][2]
            dt=validate(p,q,X)
            print(k,dt,sep='\t',file=out)
            if k in targets or '--all' in sys.argv:
                try:
                    result=topology(p,q)
                    confirmations+=1
                    if k in targets:print(k,dt,result,flush=True)
                except (ValueError,RuntimeError) as e:
                    if k in targets:raise
                    print('inconclusive',k,str(e)[:90],flush=True)
    print('oriented extending isometries',confirmations)
