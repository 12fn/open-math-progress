"""Check that both transcripts cover exactly the required parameters."""
from pathlib import Path
import sys

# Enumerate by factoring the difference of squares, including equality.
expected = {}
for t in range(1,136):
    for a in range(1,7*t+1):
        b,r = divmod(7*t,a)
        if r==0 and a<b and (a+b)%2==0:
            expected[((a+b)//2,a)]=t

front = Path('cert/frontiers.txt').read_text().splitlines()
cross = Path(sys.argv[1] if len(sys.argv)>1 else 'cert/cross.txt').read_text().splitlines()
data = [tuple(map(int,s.split()[:3])) for s in front]
secondary = [tuple(map(int,s.split())) for s in cross]
if [(n,w) for n,w,c in data] != sorted(expected):
    raise ValueError("wrong parameters in frontier transcript")
if [(n,w,c) for n,w,c in data if c] != [(33,21,24)]:
    raise ValueError("wrong nonzero count")
if sorted(secondary) != sorted((n,w,t) for (n,w),t in expected.items() if t<135):
    raise ValueError("wrong parameters in second computation")
print("matching candidate lists, equality widths",
      sorted(w for (n,w),t in expected.items() if t==135))
