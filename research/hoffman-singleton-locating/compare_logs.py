"""Optional consistency check of saved transcripts. The proof checker is verify.cpp."""
from pathlib import Path
import re

def require(ok):
    if not ok:
        raise SystemExit("Inconsistent transcripts")

def read_cases(records):
    table={}
    for i, row in records:
        require(i not in table and len(row)==6)
        table[i]=row
    require(set(table)==set(range(43)))
    return table

output=Path('verification.log').read_text().splitlines()
require(output[-1]=="VERIFIED UNSAT for six colours")
require(output[0]=="Nonempty independent sets 14134825, types 65, profiles 158987, first types 29")
require(output[1]=="Generated group 252000, first orbits 43")
replay=read_cases((int(re.fullmatch(r'"(\d+)\.txt"',r[1])[1]),list(map(int,r[2:])))
                  for r in map(str.split,output[2:-2]) if r[0]=="Checked")
generator=read_cases((int(r[0]),list(map(int,r[2:8])))
                     for r in map(str.split,Path('search/full.log').read_text().splitlines()))
require(replay==generator)
for i,counts in replay.items():
    with open(f'certificate/{i:02d}.txt') as f:
        require(len(next(f).split())==4)
        s=[0]*6
        for line in f:
            vals=list(map(int,line.split()))
            require(len(vals)==8)
            s[0]+=1
            for j,v in enumerate(vals[3:],1):
                s[j]+=v
        require(s==counts)
totals=list(map(sum,zip(*replay.values())))
require(output[-2]=="Totals "+" ".join(map(str,totals)))
print("All 43 case transcripts and totals agree",totals)
