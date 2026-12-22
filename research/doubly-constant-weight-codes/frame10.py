"""Reproduce the 11 size-ten frames using the optional C++ heuristic."""
from pathlib import Path
from subprocess import check_output
for a in range(11):
    g=2 if a in (4,6,8,10) else 1
    seed,steps,reps=(123,1000000,1) if a<4 else (7914,5000000,20) if a==7 else (5293,3000000,5)
    output=check_output(list(map(str,('./findframe',20,20+2*a,g,0,0,seed,steps,reps))))
    with Path(f'frames/10-{a}').open('w') as f:
        for l in output.splitlines():
            q=list(map(int,l.split()))
            for i in range(g): print(*(x^i for x in q),file=f)
