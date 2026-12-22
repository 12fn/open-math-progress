from smooth2 import *
import csv
targets={d['name']:int(d['top'])+1 for d in csv.DictReader(open('results.csv')) if d['separation'] or d['name'].startswith('L11n274')}
def main():
 results={}
 for n,g in targets.items():
    L=get(ds[n])
    a=solve(L,g,0)
    if a==None:a=solve(L,g,2)
    if a==None:a=solve(L,g,0,1)
    print(n,g,a is not None,flush=True)
    if a is not None:results[n]=a
 json.dump(results,open('plus.json','w'))
if __name__=='__main__':main()
