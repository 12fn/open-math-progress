#!/usr/bin/env python3
"""Optional explicit target solutions. Example: python3 moves.py 17 17 --print"""
import sys
sys.dont_write_bytecode=True
import argparse
from functools import lru_cache
import verify as v

@lru_cache(None)
def prepare():
    old=v.old
    data=old.load_all(False)
    for fn in (v.here/'bank').glob('*.gz'):
        w,m,l=map(int,fn.stem.split('_'))
        if l>=0 and w-m<=30:
            data['zdirect'][m,l,w-m]=v.check(v.read(fn),w,m,l,True)
    z=old.z_table(data,36,32)
    return data,z,old.a_table(data,z,20)

def solve(h,t):
    assert 4<=h<=20 and 0<=t<=h
    mv=v.old.a_moves(*prepare(),h,t)
    assert len(mv)==(2<<h)-2
    v.old.check_target_moves(h,t,mv)
    return mv

def main():
    desc='Replay a solution to target 2^t on T_h (4 <= h <= 20) or run the whole range.'
    ap=argparse.ArgumentParser(description=desc)
    ap.add_argument('height',nargs='?',type=int)
    ap.add_argument('depth',nargs='?',type=int)
    ap.add_argument('--print',action='store_true',help='write source and destination heap indices, one move per line')
    args=ap.parse_args()
    if args.height is not None and args.depth is not None:
        mv=solve(args.height,args.depth)
        if args.print:
            for x,y in mv:print(x,y)
        else:print(len(mv),'moves replayed')
    elif args.height is None and args.depth is None and not args.print:
        for h in range(4,21):
            n=sum(len(solve(h,t)) for t in range(h+1))
            print('T_%d complete:'%h,h+1,'depths,',n,'moves',flush=True)
    else:ap.error('supply both height and depth for a single replay')
if __name__=='__main__':main()
