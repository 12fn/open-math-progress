#!/usr/bin/env python3
"""Entry point for the complete verification in proof.md."""
import sys
sys.dont_write_bytecode=True
import json
from fractions import Fraction as F
from arithmetic import Stock,W
import verify as v
from verify import old,here,reject_number

def verify_blocks(data):
    patterns=[[(15,0)],[(15,1)],[(6,0),(9,1)],[(7,0),(8,1)]]
    assert len(data)==len(patterns)
    for moves,expected in zip(data,patterns):
        assert all(type(x) is int for pair in moves for x in pair)
        P=old.play(dict.fromkeys(range(1,16),1),moves)
        assert sorted((b,3-old.depth(x)) for x,b in P.items() if b)==expected

def verify_small(D):
    # Use only the short export certificates and the old chains, independently
    # of which derivations the new tables use.
    D=dict(D,zdirect=D['zdirect'].copy())
    for fn in sorted(here.glob('z*_*.json')):
        c=json.loads(fn.read_text(),parse_float=reject_number,parse_constant=reject_number)
        k=c['m'],c['l'],c['c']
        old.check_z_moves(*k,c['moves'])
        D['zdirect'][k]=c['moves']
    Z=old.z_table(D,30,24)
    A=old.a_table(D,Z,16)
    for h in (15,16):
        for t in range(h+1):
            mv=old.a_moves(D,Z,A,h,t)
            assert len(mv)==(2<<h)-2
            old.check_target_moves(h,t,mv)
        leaf=json.loads((here/f'leaf{h}.json').read_text(),parse_float=reject_number,parse_constant=reject_number)
        assert leaf['h']==leaf['t']==h
        old.check_target_moves(h,h,leaf['moves'])
        print(f'All depths replayed on T_{h} including the stored leaf sequence.',flush=True)

def constants():
    assert W==65536
    # Both choices of H in (1), using the smaller one.
    for L,u,w,factor,Q in ((45,W,2**20,8,7680),(100,2**20,2**46,25,30720)):
        H=15<<(L-4)
        assert factor*(2*L)**2<=u and 30*w**2<=H and 4000*Q*w<=H
    assert 25*(2*(W//2+2))**2<=2**46
    assert 25*(8*46)**2<=2**45 and 47**2<2*46**2
    assert 15*2**46>=16*4000*32
    # Rounding, divisibility and supply estimates (Sections 3.2-3.4).
    assert 1-F(1,60*W)>=F(99,100)
    assert F(2*W,2*W-1)+F(1,60*W)<=F(101,100)
    assert F(99,200)-F(3,60)>=F(44,100) and F(101,200)+F(3,60)<=F(56,100)
    assert F(99,100)*4000>=3900 and F(3,4)+F(1,15*3900)<=F(76,100)
    assert F(24,100)*3900>=1 and F(15*101,100*W)<F(15,16)
    assert F(44,100)*(1-F(1,W))-F(15*101,100*W)-F(1,16)-F(1,30*W)>=F(37,100)
    assert 37*8>56*4 and 37*25>56*10
    assert W//2-17>W//4

def main():
    constants()
    verify_blocks(json.loads((here/'blocks.json').read_text(),parse_float=reject_number,parse_constant=reject_number))
    stock=Stock('--expand' in sys.argv)
    stock.primers()
    print('F1-F3 verified, including all 147 upper exports.',flush=True)
    stock.all_rows()
    stock.closure()
    print('All finite hypotheses verified.',flush=True)
    verify_small(stock.orig)
    if '--expand' in sys.argv:
        import replay
        blocks=json.loads((here/'blocks.json').read_text(),parse_float=reject_number,parse_constant=reject_number)
        for f in ('bands','sevens','xs'):
            row=min(v.read(here/(f+'.gz')),key=lambda x:x[2])
            n=replay.expand(row,blocks,stock.orig['shave'])
            print(f,row[:3],n,'moves replayed',flush=True)
    print('PASS')

if __name__=='__main__':main()
