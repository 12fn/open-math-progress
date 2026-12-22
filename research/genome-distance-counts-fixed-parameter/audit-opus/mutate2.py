import sys; sys.dont_write_bytecode=True
sys.path.insert(0,'..')
import indep,fpt,evaluate,boxes
from base.distances import moments
b=boxes.boxes(4); print(*b,sep='\n')
orig=evaluate.boxes
for n in range(4,17):
    W=moments(n); good=indep.table(n,5)[1:]; out=[]
    for i in range(len(b)):
        bs=b[:i]+(b[i]._replace(score=b[i].score+1),)+b[i+1:]
        evaluate.boxes=lambda q,bs=bs:bs
        try: r='same' if fpt.rows(n,5,W,force=True)==good else 'DIFF'
        except Exception as e: r=type(e).__name__
        out.append(r)
    print(n,out)
