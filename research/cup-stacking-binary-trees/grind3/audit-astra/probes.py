"""Deliberately call upstream checkers on malformed in-memory inputs only."""
import sys
from local import ROOT,blocks,read
import json
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT))
import verify,packing

def rejected(func,*args):
    try:
        func(*args)
    except (KeyError,ValueError,AssertionError,IndexError):
        return
    raise RuntimeError('unexpected success',func)

def test_shave():
    p=blocks()
    fake=dict(h=41,K=3,L0=7,Lmax=8,L1=7,
              base=[[[[15,0]],10,p[0]],[[[15,1]],6,p[1]]],
              steps=[[8,[15,1],0,5/3,6]])
    # Check through exactly the inherited JSON path. The transfer of 10
    # stacks to 6 receivers cannot finish with 40 on each (all are 15Z).
    rec=json.loads(json.dumps(fake))
    result=verify.old.check_shave(rec)
    print('ACCEPTED step',rec['steps'],'result',result)
    assert result==(41,3,8,{1:12}) and (41-1)%15
    for integral in (1,2):
        rec['steps'][0][3]=integral
        rejected(verify.old.check_shave,rec)
    # The real band for the same parameters is a different, valid construction.
    print('real band',verify.old.check_shave(read(ROOT.parent/'allv2/sc/s_w41_K3_L8.json')))

def test_verify():
    # A 42 and a 40 cannot supply two 41s. Fractional rows can.
    p,s,d=42,[1,0,1,0],{41:2}
    fake=[(41,2,(0.5,0,0.5,0))]
    packing.verify(p,s,d,fake)
    print('ACCEPTED fractional witness',fake,'for',s,d)
    assert 41 not in {0,40,42,82}
    rejected(packing.verify,p,s,d,[(41,2,(0,1,0,0))])
    # Check endpoint restrictions with examples that distinguish length,
    # occupancy, freezing, empty paths, and the two available tails.
    rejected(verify.old.play,{1:1,2:0},[(1,2)])
    rejected(verify.old.play,{1:1,2:1,3:1},[(2,1),(2,1)])
    rejected(verify.old.play,{1:2,2:1},[(1,2)])
    rejected(verify.old.play,{1:1,2:1},[(1,2)],None,{1})
    assert verify.old.play({1:2,4:1},[(1,4)])[4]==3
    assert verify.play(7,2,[(-1,0),(0,2)])[2]==3
    rejected(verify.play,7,1,[(-1,0),(0,2)])
    rejected(verify.play,7,-1,[(8,16)])
    print('controls passed')

if __name__=='__main__':
    test_shave()
    test_verify()
