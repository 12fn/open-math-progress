"""Usage: python3 checks/mutation_test.py
Corrupts certificate.json in many ways; check_all.py must reject every one and accept the original."""
import json,subprocess,sys,copy,os,tempfile,random
here=os.path.dirname(os.path.abspath(__file__)); chk=os.path.join(here,'check_all.py'); src=os.path.join(here,'certificate.json')
C=json.load(open(src)); rng=random.Random(7)
def run(c):
    with tempfile.NamedTemporaryFile('w',suffix='.json',delete=False) as f: json.dump(c,f)
    r=subprocess.run([sys.executable,chk,f.name],capture_output=True,text=True); os.unlink(f.name)
    return r.returncode,(r.stdout.strip().splitlines() or [''])[-1]+r.stderr[-80:]
assert run(C)[0]==0,'original rejected'
M=[]
for i in range(6):
    for _ in range(3):                      # flip one pair
        c=copy.deepcopy(C); E=[tuple(e) for e in c['sets'][i]['edges']]; p=tuple(sorted(rng.sample(range(6),2)))
        E.remove(p) if p in E else E.append(p); c['sets'][i]['edges']=E; M.append(('flip %s in set %d'%(p,i),c))
    c=copy.deepcopy(C); c['sets'][i]['a'][0]+=1; M.append(('wrong a in set %d'%i,c))
    c=copy.deepcopy(C); c['sets'][i]['b']=[-1,0,2]; M.append(('wrong b in set %d'%i,c))
c=copy.deepcopy(C); c['sets'].pop(); M.append(('a set missing',c))
for k in C['caps']:
    c=copy.deepcopy(C); c['caps'][k]-=2; M.append(('cap k=%s lowered by 2 (not provable or not true)'%k,c))
for k in ('9','10','11','12'):
    c=copy.deepcopy(C); c['caps'][k]+=6+6*(k=='12'); M.append(('cap k=%s raised until too weak'%k,c))
for k in C['maxima']:
    if k=='4':
        c=copy.deepcopy(C); c['maxima'][k]=[5,1]; M.append(('maximum k=4 changed',c)); continue
    c=copy.deepcopy(C); t=c['maxima'][k]; t[0]+=1; t[1]-=1; M.append(('maximum k=%s shifted up'%k,c))
    c=copy.deepcopy(C); t=c['maxima'][k]; t[0]-=1; t[1]+=1; M.append(('maximum k=%s shifted'%k,c)) if sorted([t[0],t[1]])!=sorted(C['maxima'][k][:2]) else None
for k in C['maximiser_classes']:
    c=copy.deepcopy(C); c['maximiser_classes'][k]+=1; M.append(('class count k=%s'%k,c))
bad=0
for name,c in M:
    r,msg=run(c); print('rejected' if r else 'ACCEPTED',name,'|',msg[:110]); bad+=r==0
print(len(M),'mutants,',bad,'accepted'); sys.exit(bad>0)
