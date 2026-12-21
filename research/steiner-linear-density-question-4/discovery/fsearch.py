from subprocess import run,PIPE
import sys
m,k,N=map(int,sys.argv[1:4])
s=m%k
for t in sys.argv[4:]:
    a=abs(float(t))
    val=(1-3*a)*(k-s)/(s*(4*a-1))
    print(m,k,t,val,flush=True)
    p=run(['./fast',str(m),str(k),str(1e-6 if float(t)>0 else 0),str(N),str(val if float(t)>0 else -val),'test'+str(m)+t],stderr=PIPE,text=True)
    print(p.stderr.splitlines()[-1],flush=True)
