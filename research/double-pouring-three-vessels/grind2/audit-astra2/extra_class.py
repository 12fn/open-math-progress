"""Probe case 21 using the actual submitted solver with its cutoff removed."""
import sys
sys.path.insert(0,'..')
import check_ten,check_five
from check_four import incompatible
count=0
def probe(group,*args):
    global count
    if args:
        count+=1
        # verify_affine calls the solver with a modulus only in cases
        # 1, 3 and 21. Each of the first two accounts for 630 calls.
        if count==2*630+1:
            assert args==(0,630,None)
            for t in [56,126,216]:
                answer=incompatible(group,t,630)
                assert answer==(t==126)
                print('case 21, t =',t,'mod 630, incompatible without bound',answer,flush=True)
            raise SystemExit
    return True
check_five.incompatible=probe
check_five.verify_affine('./supplied','../ten.txt',check_ten.CASES,65536,2**45,'--ten',check_ten.REMAINING,2**80)
raise AssertionError
