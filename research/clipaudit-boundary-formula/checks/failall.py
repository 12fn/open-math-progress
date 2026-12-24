"""For every n from the first failing one to 30000 (blocks nlo..nhi, same parity): an alpha at which formula (7) is false for every n of the block.
Atom b0=s/sqrt t (s=t-2j), p=floor(10^6 b0), r=lower bound of R_nlo(p) (program A, mode L), alpha<r. If F(nhi,alpha)<p/10^6 then for n in the block
R_n^>(F(n,alpha))>=R_n(p/10^6)>=R_nlo(p/10^6)>alpha (needs b>sqrt 2; R^> is the risk under the rule ">"). Output cert_fail.txt: nlo nhi end p alpha"""
import sys,subprocess,math
from files import data,out,exe,num
from fractions import Fraction as Fr
from normcert import iv,mp,ivf,lnlow
from allalpha import zbig
from ranges import zup
def Fhi(n,al): z=zup(al) if al>Fr(1,10**8) else zbig(al,True); return int(mp.ceil(((ivf(Fr(3,40))*lnlow(n)+ivf(Fr(7,10)*z)+1)*10**6).b))
def dn(r): m,e=math.frexp(r); return Fr(int(m*2**40*(1-1e-8))-1)*Fr(2)**(e-40)
def risks(jobs):
    o=subprocess.run([exe('dpA'),'4','14'],input=''.join('%d %d %d L\n'%j for j in jobs),capture_output=True,text=True,check=True).stdout.split('\n'); return [num(l.split()[4]) for l in o if l]
def atoms(lo,hi,J): return sorted({(math.isqrt(10**12*(t-2*j)**2//t)) for t in range(lo,hi) for j in range(J)})
f=open(out('cert_fail.txt'),'w'); undecided=[]
for e,start in ((0,300),(1,301)):
    n=start; last=None; k0=20
    while n<=30000:
        w=0 if n<1500 else int(n*.01)//2*2
        nh=n+w; P=atoms(12,60,6) if n<400 else atoms(12,40,3) if n<1500 else atoms(12,60,2)
        if last: P=[p for p in P if abs(p-last)<=600000]
        best=None
        for p,r in zip(P,risks([(n,e,p) for p in P])):
            if not 0<r<.01: continue
            al=dn(r); g=p-Fhi(nh,al)
            if g>0 and (best is None or g>best[0]): best=(g,p,al)
        if best: f.write('%d %d %d %d %s\n'%(n,nh,e,best[1],best[2])); last=best[1]
        else: undecided.append(n); last=None
        n=nh+2
print('no failing alpha found for n =',undecided)
f.close(); assert sorted(undecided)==[n for n in range(300,353) if n%2==0 or n<=333]; print('ALL OK')
