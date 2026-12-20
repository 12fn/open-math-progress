# Brute-force control for upper_enum.c on small (k,v): direct shift-intersection definition, no pruning.
import itertools, subprocess, sys
def brute(k,v,m):
    cnt=0
    for rest in itertools.combinations(range(1,v),k-1):
        A=(0,)+rest
        gaps=[A[i+1]-A[i] for i in range(k-1)]
        if v-A[-1] < max(gaps): continue
        S=set(A)
        if any(len(S & {(a+t)%v for a in A})>2 for t in range(1,v)): continue
        D={min((a-b)%v,(b-a)%v) for a in A for b in A if a!=b}
        if len(D)<=m: cnt+=1
    return cnt
bad=0
for k,v,m in [(5,26,5),(5,26,6),(5,31,6),(6,24,8),(6,30,8),(6,31,9),(6,32,8),(6,33,9),(7,28,11),(7,29,12),(7,30,12)]:
    b=brute(k,v,m)
    out=subprocess.run(['./upper_enum',str(k),str(m),str(v),str(v)],capture_output=True,text=True).stdout.strip().splitlines()[-1]
    import re; e=int(re.search(r'm=(\d+) nodes',out).group(1))
    print(k,v,m,'brute',b,'enum',e,'OK' if b==e else 'MISMATCH'); bad|=b!=e
sys.exit(bad)
