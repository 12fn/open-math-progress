"""Second computation. Does not import the primary verifier."""
import argparse
import subprocess
from pathlib import Path

def demand(p,why):
    if not p: raise ValueError(why)

def load(name):
    return [l.split() for l in Path('cert',name+'.txt').read_text().splitlines()]

def audit(records):
    # Use (w,h) instead of (w,W). Test the color sum directly.
    remaining=set()
    for w in range(1,42):
        for h in range(1,841):
            area=w*(w+2*h)
            if area>=1680:break
            if area%6: continue
            n=area//6
            W=w+h
            weight=(W%2)*W - ((-1)**w)*(h%2)*h
            if (2*n-weight)%4==0:
                remaining.add((w,W))
    for row in records:
        demand(all(x.isascii() and x.isdecimal() and str(int(x))==x for x in row[1:-1]),row)
        t,u,v=row[:3]
        w,W=int(u),int(v)
        demand(t in ['C','T','Z','B'] and row[-1]=='NO',row)
        if t=='T':
            demand(w<=20 and 0<W<64,row)
            covered={(x,y) for x,y in remaining if x==w and y>=w+W+4}
        else:
            demand(W<64,row)
            covered={(w,W)}
        demand(covered and covered<=remaining,row)
        remaining-=covered
        if t=='B':
            d,h=map(int,row[3:5])
            demand(len(row)==8 and W-w<=d and 4<=h<=15 and d+h<=W,row)
        if t=='Z':demand(row[3] in ('0','1'),row)
    demand(not remaining,remaining)

def execute(row):
    typ,u,v=row[:3]
    def call(prog,*args):
        return subprocess.run(['./'+prog,*args],check=True,text=True,capture_output=True)
    if typ=='T':
        out=call('strip',u,v,u).stderr.splitlines()
        demand(out[-1].split()[:3]==[u,v,'0'],row)
        result=[x.split()[2] for x in out]+['NO']
        expected=row[3:]
    elif typ=='C':
        a=call('search',u,v,'1000000','0','1').stderr.split()
        result=[a[5],a[4]]
        expected=row[3:]
    else:
        k=5 if typ=='B' else 4
        result=call('second' if typ=='B' else 'zdd',*row[1:k]).stdout.split()
        expected=row[k:]
    demand(result==expected and result[-1]=='NO',f'transcript mismatch for {row[:3]}')
    print('confirmed',typ,u,v,flush=True)

def boundaries(row):
    # Optional call into the primary checker on the identical cuts.
    result=subprocess.check_output(['./rows', *row[1:5]],text=True,stderr=subprocess.DEVNULL).split()
    _,_,v,d,h=row[:5]
    demand(len(result)==int(v)-int(h)+1,row)
    demand([result[int(d)-1],result[-2],result[-1]]==row[5:],row)
    print('matching boundaries',*row[1:5],flush=True)

def all_records():
    return load('small')+load('Z')+load('B')

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--part',choices=['all','small','Z','B','audit','boundaries'],default='all')
    part=parser.parse_args().part
    records=all_records()
    audit(records)
    print('coverage verified',flush=True)
    if part=='boundaries':
        for row in load('B'):boundaries(row)
    elif part!='audit':
        for row in records if part=='all' else load(part):
            execute(row)
    print('PASS',part)
if __name__=='__main__':main()
