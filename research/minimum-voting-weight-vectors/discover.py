"""Build a proposed list of all minimizers using thresholds and interval products."""
from itertools import product, combinations
import json

base = (92,160,313,320,405)
q = 1292
blocks = (323,76,68)
thresholds = sorted({q-323*x-76*y-68*z for x,y,z in product(range(5),range(18),range(20))})
def interval(w):
    return (max(t for t in thresholds if t<=w),min(t for t in thresholds if t>w))
ref = (93,161,313,320,405)
rules = []
for n in range(1,5):
    for S in combinations(range(5),n):
        rules.append((S,*interval(sum(ref[i] for i in S))))
answers = []
for row in product(*(range(*interval(w)) for w in ref)):
    if sum(row)==q and all(l<=sum(row[i] for i in S)<u for S,l,u in rules):
        answers.append(row+blocks)
print(len(answers))
print(json.dumps(answers))
