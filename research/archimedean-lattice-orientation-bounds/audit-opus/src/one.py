"""growth of named templates; args: DIR names..."""
import sys,strips
for s in sys.argv[2:]:
    import json
    rec=json.load(open(f'{sys.argv[1]}/data/{s}.json'));b=strips.valid(s[:-1],s[-1],rec);sz,lo,hi=strips.growth(rec);p=1/(b*rec[2])
    print(s,sz,lo**p,hi**p,strips.bounds[s[:-1]][s[-1]])
