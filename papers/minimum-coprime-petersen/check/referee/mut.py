# Mutation test of ./strides: swap two entries; every mutant accepted by 'proof' must be a genuinely valid certificate,
# judged here by rebuilding whole graphs ('range') and, for lists, by a separate naive gcd test.
import random,subprocess,os
from math import gcd
os.makedirs('mut',exist_ok=True); random.seed(5); res={}
def naive(L,n,s,closed):
    for i in range(n):
        if gcd(L[2*i],L[2*i+1])>1: return False
        for r,d in ((0,1),(1,s)):
            if (closed or i+d<n) and gcd(L[2*i+r],L[2*((i+d)%n)+r])>1: return False
    return True
for s in (1,3,5,7):
    base=[list(map(int,l.split())) for l in open(f's{s}.dat')]
    for kind in ('even','odd','closed','open'):
        for trial in range(25):
            L=[r[:] for r in base]
            q={'even':0,'odd':1,'closed':random.randrange(2,2+249-2*s),'open':random.randrange(len(L)-210,len(L))}[kind]
            i,j=random.sample(range(len(L[q])),2); L[q][i],L[q][j]=L[q][j],L[q][i]
            open(f'mut/s{s}.dat','w').write('\n'.join(' '.join(map(str,r)) for r in L)+'\n')
            run=lambda *a: subprocess.run(['../strides',str(s),*a],cwd='mut',capture_output=True).returncode==0
            a=run('proof'); extra=''
            if kind in('closed','open'):
                g=naive(L[q],len(L[q])//2,s,kind=='closed')
                if kind=='closed': assert a==g
                else: assert not a or g      # open also needs smooth exposed labels
            if a: assert run('range','1','700')
            res[kind,a]=res.get((kind,a),0)+1
print('(list, accepted): count',res); print('all accepted mutants are valid certificates')
