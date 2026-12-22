import sys; sys.dont_write_bytecode=True
sys.path.insert(0,'..')
import indep,fpt,evaluate,boxes
from base.distances import moments
b=boxes.boxes(4); print(*b,sep='\n')
orig=evaluate.boxes
for n,dl in ((9,-1),(9,2),(12,-1),(12,2),(16,-1),(16,2)):
    W=moments(n); good=indep.table(n,5)[1:]; out=[]
    for i in range(len(b)):
        bs=b[:i]+(b[i]._replace(score=b[i].score+dl),)+b[i+1:]
        evaluate.boxes=lambda q,bs=bs:bs
        try: r='same' if fpt.rows(n,5,W,force=True)==good else 'DIFF'
        except Exception as e: r=type(e).__name__
        out.append(r)
    print(n,dl,out)
