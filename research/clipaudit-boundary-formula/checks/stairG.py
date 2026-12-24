"""Formula G(n,alpha) of gform.py: staircase certificate for ALL alpha in (0,1/2].
Chain stops when the risk is 0 or the threshold is >= BMAX (closed bound in proof.md).
usage: stairG.py small|mid END   ; output cert_G_*.txt lines: nlo nhi end alpha p r alpha' """
import sys,subprocess
from fractions import Fraction as Fr
from mpmath import mp
from files import data,out,exe,num
def upr(r):
    x=Fr(r)*(1+Fr(3,10**9))
    if x==0: return x
    k=40-(x.numerator.bit_length()-x.denominator.bit_length()); y=x*Fr(2)**k; return Fr(-(-y.numerator//y.denominator))/Fr(2)**k
def dp(jobs,nt=4):
    o=subprocess.run([exe('dpA'),str(nt),'14'],input='\n'.join('%d %d %d U'%j for j in jobs)+'\n',capture_output=True,text=True,check=True).stdout.split('\n')
    res=[num(l.split()[4]) for l in o if l]; assert len(res)==len(jobs); return res
def run(blocks,fn):
    from gform import Glow,BMAX
    st=[(b,Fr(1,2)) for b in blocks]; bad=[]; f=open(out(fn),'a')
    while st:
        jobs=[(b[1],b[2],Glow(b[0],al)) for b,al in st]; rs=dp(jobs); ns=[]
        for (b,al),j,r in zip(st,jobs,rs):
            a2=upr(r)
            if a2>=al: bad.append((b,float(al),r,j[2])); continue
            f.write('%d %d %d %s %d %s %s\n'%(b+(al,j[2],r.hex(),a2)))
            if a2>0 and Glow(b[0],a2)<BMAX: ns.append((b,a2))
        st=ns
    f.close(); return bad
if __name__=='__main__':
    e=int(sys.argv[2]); fn='cert_G_%s_%d.txt'%(sys.argv[1],e); open(out(fn),'w').close()
    if sys.argv[1]=='small':
        bad=run([(n,n,e) for n in range(100+e,1001,2)],fn); print('failed',len(bad),bad[:20]); assert not bad
    else:
        bl=[]; lo=1000+e
        while lo<=10**6: hi=max(lo,min(int(lo*1.12)//2*2+e,10**6+e)); bl.append((lo,hi,e)); lo=hi+2
        while bl:
            bad=run(bl,fn); print('failed',bad,flush=True); bl=[]
            for (lo,hi,x),al,r,p in bad:
                assert lo<hi,('failure',lo,al,r,p)
                m=(lo+hi)//4*2+x; m=max(lo,m if m<hi else hi-2); bl+=[(lo,m,x),(m+2,hi,x)]
    print('ALL OK')
