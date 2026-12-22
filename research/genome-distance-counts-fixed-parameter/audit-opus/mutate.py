"""Oracle sensitivity: count each optimal packing instead of each inventory? drop groups of size>=3?"""
import sys; sys.dont_write_bytecode=True
sys.path.insert(0,'..')
import indep,fpt,evaluate,boxes
from base.distances import moments
b=boxes.boxes(4)
W=moments(12); good=indep.table(12,5)[1:]
orig=evaluate.boxes
for name,bs in (('drop last box',b[:-1]),('duplicate one box',b+(b[1],)),('score off by one in a box',b[:1]+(b[1]._replace(score=b[1].score+1),)+b[2:])):
    evaluate.boxes=lambda q,bs=bs:bs
    try: r=fpt.rows(12,5,W,force=True)==good
    except Exception as e: r=type(e).__name__+' '+str(e)[:60]
    print(name,'->',r)
evaluate.boxes=orig; print('unmutated ->',fpt.rows(12,5,W,force=True)==good)
