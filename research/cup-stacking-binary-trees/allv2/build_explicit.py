# (untrusted helper) write explicit move lists for every target depth of T_h, h in argv, into explicit/h{h}_t{t}.json,
# by expanding the reduction chains found so far. check.py replays these files independently of how they were made.
import sys, json, os, check
D=check.load_all(False)
Z,A,H,m0,Dd,HB=check.summary(D,cmax=20,hmax=30)
os.makedirs('explicit',exist_ok=True)
for h in map(int,sys.argv[1:]):
    for t in range(h+1):
        mv=check.a_moves(D,Z,A,h,t)
        if mv is None: print('no chain for',h,t); continue
        check.check_target_moves(h,t,mv)
        json.dump({'h':h,'t':t,'moves':[list(m) for m in mv]},open(f'explicit/h{h}_t{t}.json','w'))
        print('wrote',h,t,len(mv))
