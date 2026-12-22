"""Referee mutation tests against the author's checker (run inside a scratch copy)."""
import sys,copy,json,os
os.chdir(sys.argv[1]);sys.path.insert(0,'.')
import geometry,check,local,report
from check import read,check as chk
at=geometry.atlas_check();B=json.load(open('bounds.json'))
def t(name,f):
    try:f()
    except (AssertionError,KeyError,IndexError,ValueError) as e:print('rejected ',name,'('+type(e).__name__+')');return
    print('ACCEPTED ',name)
def drop(rec,k):
    r=copy.deepcopy(rec);r[3].pop(k);f=lambda i:i-(i>k)
    r[4]=[[f(i),f(j),d] for i,j,d in r[4] if k not in(i,j)];r[5]=[f(a) for a in r[5] if a!=k];return r
def run(n,m,rec,rows=None,q=None):chk(at,n,m,rec,rows or read(n+m,'vec'),q or B[n][m])
for n in ['tdT','dHx'[:2],'Q','E','mmT','dtdT']:
    for m in 'UL':
        rec=read(n+m,'json');V=rec[3]
        top=max(range(len(V)),key=lambda i:V[i][2]);bot=min(range(len(V)),key=lambda i:V[i][2])
        for lab,k in(('top',top),('bottom',bot)):
            t(f'{n}{m} shrunken strip, {lab} site removed (geometry alone)',lambda:geometry.check_strip(at,n,m,drop(rec,k)))
        r=copy.deepcopy(rec);r[2]+=1;t(f'{n}{m} width overstated',lambda:geometry.check_strip(at,n,m,r))
n='E';m='U';r=read('EU','json');r2=copy.deepcopy(r);r2[0]='Q'
t('E strip presented as Q',lambda:run('Q','U',r2,read('EU','vec')))
r=read('SU','json');r2=copy.deepcopy(r);r2[0]='T';t('square strip presented as triangular',lambda:geometry.check_strip(at,'T','U',r2))
r=read('TL','json');r2=copy.deepcopy(r);r2[5]=[len(r[3])-1];t('triangular lower strip, root moved to the far side',lambda:geometry.check_strip(at,'T','L',r2))
r=read('tdTL','json');r2=copy.deepcopy(r);r2[5]=list(range(len(r[3])));t('root joined to every site',lambda:geometry.check_strip(at,'tdT','L',r2))
r=read('tdTU','json');r2=copy.deepcopy(r);r2[4].append(r2[4][0]);t('duplicate edge',lambda:geometry.check_strip(at,'tdT','U',r2))
for i in range(0,len(r[4]),9):
    r2=copy.deepcopy(r);r2[4].pop(i);t(f'upper strip edge {i} deleted (geometry alone)',lambda:geometry.check_strip(at,'tdT','U',r2))
r=read('tdTL','json');r2=copy.deepcopy(r);r2[4].pop(5);t('lower strip edge deleted, old vector',lambda:run('tdT','L',r2))
v=read('tdTU','vec');t('duplicated vector row',lambda:run('tdT','U',read('tdTU','json'),v+[v[0]]))
v2=copy.deepcopy(v);v2[7][-1]=0;t('zero weight',lambda:run('tdT','U',read('tdTU','json'),v2))
t('U certificate used as L',lambda:run('tdT','L',read('tdTU','json'),v,B['tdT']['U']))
t('upper bound lowered by 1e-6',lambda:run('tdT','U',read('tdTU','json'),v,B['tdT']['U']-1))
A=json.load(open('atlas.json'));bak=json.dumps(A)
def atl(M):
    json.dump(M,open('atlas.json','w'))
    try:a=geometry.atlas_check();local.snubs(a)
    finally:open('atlas.json','w').write(bak)
M=copy.deepcopy(A);M['E'],M['Q']=M['Q'],M['E'];t('atlas: E and Q swapped',lambda:atl(M))
M=copy.deepcopy(A);M['mT']=M['T'];t('atlas: triangular listed as kagome',lambda:atl(M))
M=copy.deepcopy(A);M['T'][0][1][1]+=1;t('atlas: one shift altered',lambda:atl(M))
M=copy.deepcopy(A);M['S']=[[[a,2*x,y] for a,x,y in f] for f in A['S']];t('atlas: index-2 sublattice shifts',lambda:atl(M))
M=copy.deepcopy(A);M['tmT']=M['tmT'][:-1];t('atlas: face missing',lambda:atl(M))
txt=open('README.md').read();import re
for a,b in [('all 36 transfer','all 38 transfer'),('$7245','$7246'),('2.632503652','2.532503652'),('|R|2.097345|','|P|2.097345|')]:
    t(f'report: text changed {a} -> {b}',lambda:report.verify(txt.replace(a,b)))
