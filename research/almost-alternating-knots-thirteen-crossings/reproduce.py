"""Recreate all chosen positive and upper-bound witnesses by discovery.
Not part of verification. Python 3.11+, GNU C++17."""
import json,subprocess,sys
def run(*args,**kw):return subprocess.run(args,check=True,**kw)
for name,src,opts in [('baseline','search', ['-DNO_BIGON']),('search','search',[]),
                     ('two','search',['-DTWO']),('twoearly','search',['-DNO_BIGON','-DTWO']),
                     ('macro','macro',[]),('export_words','export',[])]:
    run('g++','-std=c++17','-O2',*opts,src+'.cpp','-o',name)
programs={'first':('baseline',500,3,0),'second':('baseline',30000,5,1),
          'third':('search',1500,3,0),'deeper':('search',30000,4,1),
          'goals':('search',60000,4,1),'macro':('macro',80000,5,4),
          'batch':('macro',45000,5,4),'two':('twoearly',30000,5,1),
          'twofix':('two',8000,4,1)}
source={l.split()[0]:l for l in open('input')}
found={}
for key,(exe,*args) in programs.items():
    cases=[l.split()[0] for l in open('runs/'+key)]
    print(key,len(cases),flush=True)
    out=run('./'+exe,*map(str,args),input=''.join(source[k] for k in cases),
            stdout=subprocess.PIPE,text=True).stdout
    for l in out.splitlines():
        k,steps,c,*m=l.split()
        if c=='1' or c=='2' and key.startswith('two'):
            found[k]=min(found.get(k,(3,)),(int(c),len(m),l))
    with open('repeat.'+key,'w') as f:f.write(out)
miss=[]
for r in open('paths'):
    k,_,c,*m=r.split()
    if k not in found or found[k][2].split()[2:]!=[c,*m]:miss.append(k)
print('unreproduced',len(miss),miss[:30])
if miss:sys.exit(1)
