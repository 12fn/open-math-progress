"""Altered certificates and altered statements. Each must be rejected by the checker, for the stated reason; the unaltered control must pass. usage: altered.py WORKFOLDER"""
import os,subprocess,sys
from fractions import Fraction as Fr
from files import data
W=sys.argv[1]; HERE=os.path.dirname(os.path.abspath(__file__))
def rows(f,top): return [l.split() for l in data(f) if int(l.split()[0])<=top]
S=rows('cert_small.txt',60); FA=rows('cert_fail.txt',430); GG=[r for f in ('cert_G_small_0.txt','cert_G_small_1.txt') for r in rows(f,110)]
def write(f,R):
    with open(os.path.join(W,f),'w') as h: h.writelines(' '.join(r)+'\n' for r in R)
write('gparams.txt',[data('gparams.txt').read().split()])
env=dict(os.environ,CLIPAUDIT_DATA=W)
CMD={'cert':['check_cert.py','upto=60','1','t.txt'],'fail':['check_fail.py','upto=430'],'G':['check_G.py','upto=110','1','t.txt']}
def go(kind,R):
    write({'fail':'cert_fail.txt'}.get(kind,'t.txt'),R); r=subprocess.run([sys.executable,'-B',os.path.join(HERE,CMD[kind][0])]+CMD[kind][1:],env=env,capture_output=True,text=True); return r.returncode,r.stdout+r.stderr
for kind,R in (('cert',S),('fail',FA),('G',GG)):
    c,o=go(kind,R); assert c==0 and 'ALL OK' in o,(kind,o); print('control',kind,'accepted')
def cp(R): return [list(r) for r in R]
def link(R,i,f):
    """changes alpha' of line i and the alpha of the next line in the same way, so that the chain still looks complete"""
    R=cp(R); R[i][6]=str(Fr(R[i][6])*f); j=next(j for j in range(i+1,len(R)) if R[j][:3]==R[i][:3]); R[j][3]=R[i][6]; return R
def cell(R,i,k,v): R=cp(R); R[i][k]=v; return R
mid=lambda R,n:next(i for i,r in enumerate(R) if int(r[0])==n)+3
i=mid(S,40); j=mid(GG,104); k=len(FA)//4
def alt(R,i,k,g): return cell(R,i,k,g(R[i][k]))
T=[('formula (7): a new alpha lowered by 1e-6 of its value','cert',link(S,i,1-Fr(1,10**6)),'failed lines: [('),
 ('formula (7): threshold raised by 3e-6','cert',alt(S,i,4,lambda x:str(int(x)+3)),'failed lines: [('),
 ('formula (7): risk of program A changed by 1e-5 of its value','cert',alt(S,i,5,lambda x:(float.fromhex(x)*(1+1e-5)).hex()),'failed lines: [('),
 ('formula (7): risk replaced by nan','cert',cell(S,i,5,'nan'),'not a finite number'),
 ('formula (7): one line removed','cert',S[:i]+S[i+1:],'AssertionError'),
 ('formula (7): n=40 removed','cert',[r for r in S if r[0]!='40'],'not covered up to 60 : [40]'),
 ('statement "(7) holds for n=3": the certificate does not cover it','cert',S+[['3','3','1','1/2','1082395','0x1p-2','1/4'],['3','3','1','1/4','1554530','0x0p+0','1/1000']],'AssertionError'),
 ('failures: one alpha tripled','fail',alt(FA,k,4,lambda x:str(3*Fr(x))),'AssertionError'),
 ('failures: one alpha divided by three','fail',alt(FA,k,4,lambda x:str(Fr(x)/3)),'AssertionError'),
 ('failures: one n removed','fail',FA[:k]+FA[k+1:],"('gaps', [("),
 ('failures: statement "the first even n is 356"','fail',[r for r in FA if r[0]!='354'],"'first', 356"),
 ('formula G: a new alpha lowered by 1e-6 of its value','G',link(GG,j,1-Fr(1,10**6)),'risk '),
 ('formula G: threshold raised by 3e-6','G',alt(GG,j,4,lambda x:str(int(x)+3)),'p>G'),
 ('formula G: risk of program A changed by 1e-5 of its value','G',alt(GG,j,5,lambda x:(float.fromhex(x)*(1+1e-5)).hex()),'A and B differ'),
 ('formula G: n=104 removed','G',[r for r in GG if r[0]!='104'],'AssertionError')]
for name,kind,R,why in T:
    c,o=go(kind,R); assert c!=0 and 'ALL OK' not in o.split('\n') and why in o,(name,c,o[-600:]); print('rejected:',name)
C=[data('gparams.txt').read().split()]; C[0][3]='1/5'; write('gparams.txt',C)
c,o=go('G',GG); assert c!=0 and 'p>G' in o,o[-600:]; print('rejected: statement with 0.20 in place of 0.25 in G')
print(len(T)+1,'altered inputs rejected'); print('ALL OK')
