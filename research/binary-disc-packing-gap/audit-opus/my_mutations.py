"""AUDIT mutations. Part A: corrupt the certificate. Part B: weaken/alter the checker's mathematics so that the statement
becomes false or stronger, and see that the genuine data are then refused (sensitivity). Part C: equivalent harmless edits.
Run in a scratch copy: python3 my_mutations.py SCRATCH"""
import sys,subprocess as sp,random,os
os.chdir(sys.argv[1]); random.seed(5)
L=open('certificate.txt').read().split('\n')
def run(exe,data): 
    p=sp.run(['taskset','-c','2',exe],input=data.encode(),capture_output=True); return p.returncode,(p.stderr or p.stdout).decode().strip().split('\n')[-1]
def out(n,exe,data): print(n,'->',*run(exe,data),flush=True)
J='\n'.join
def slab(i): return L[5*i:5*i+5]
# A
m=L[:]; m[:5],m[5:10]=m[5:10],m[:5]; out('A1 swap slabs','./check',J(m))
m=L[5:]; out('A2 drop first slab','./check',J(m))
m=L[:50]; out('A3 drop last slab','./check',J(m))
m=L[:]; h=m[50].split(); h[1]='4916'; m[50]=' '.join(h); out('A4 last slab short','./check',J(m))
m=L[:]; h=m[5].split(); h[0]='4571'; m[5]=' '.join(h); out('A5 gap between slabs','./check',J(m))
m=L[:]; m[1],m[2]=m[2],m[1]; out('A6 swap type trees','./check',J(m))
m=L[:]; m[3]=m[3]+'v'; out('A7 extra leaf','./check',J(m))
m=L[:]; out('A8 trailing junk','./check',J(m)+'\n1')
rej=acc=0; msgs={}
for t in range(60): # random structural corruption: turn a random split into a leaf and drop its subtree
    s=random.randrange(11);k=1+random.randrange(4);w=L[5*s+k];
    p=random.choice([i for i in range(len(w)) if w[i] in '0123'] )
    q=p;need=1
    while need: need+= 1 if w[q] in '0123' else -1; q+=1
    lab=random.choice('xvd'); nw=w[:p]+lab+w[q:]
    # check only the affected slab, by a checker started at that slab
    m=slab(s)[:]; m[k]=nw
    if s not in msgs: 
        lo,hi=L[5*s].split()[:2]; src=open('check.cpp').read().replace('leftEnd=4532;','leftEnd=%s;'%lo).replace('while(leftEnd<4917)','while(leftEnd<%s)'%hi)
        open('one%d.cpp'%s,'w').write(src); sp.check_call(['g++','-std=c++20','-O2','one%d.cpp'%s,'-o','one%d'%s]); msgs[s]=run('./one%d'%s,J(slab(s)))[0]
    r=run('./one%d'%s,J(m))
    if r[0]: rej+=1
    else: acc+=1; print('   accepted pruned subtree of',q-p,'nodes, slab',s,'type',k-1,lab)
print('A9 60 random subtree prunings: rejected',rej,'accepted',acc,'(baseline one-slab runs all pass:',not any(msgs.values()),')',flush=True)
# B
src=open('check.cpp').read()
def B(n,*reps,data=None):
    s=src
    for a,b in reps:
        assert s.count(a)>=1,(n,a); s=s.replace(a,b,1)
    open('b.cpp','w').write(s); sp.check_call(['g++','-std=c++20','-O2','b.cpp','-o','b']); out(n,'./b',data or J(L))
B('B1 density 0.1% too small in gain',('const Range density=pi/root(12);','const Range density=(pi/root(12))*frac(9990);'))
B('B2 drop edge potentials',('edge=edge+W[h[i]]*pt(val);','edge=edge+pt(max(Z(0),val))*0+0*pt(val);'))
B('B3 edge weights doubled',('edge=edge+W[h[i]]*pt(val);','edge=edge+2*W[h[i]]*pt(val);'))
B('B4 gap term omitted from vertex claim (B=0)',('par.B.l>=((par.N-par.Zeta)*par.K).h','0>=((par.N-par.Zeta)*par.K).h'))
B('B5 gap term B doubled in triangles',('l.rows[b];\n                cost=','l.rows[b]; w.extra=2*w.extra;\n                cost='))
B('B6 slopes +2% in value test',('(arg*w.slope+w.extra*box[2]).h','(arg*w.slope*frac(10200)+w.extra*box[2]).h'))
B('B7 slopes +10% in derivative test',('Range rate=w.slope*pt(max(Z(0),deriv.h));','Range rate=w.slope*frac(11000)*pt(max(Z(0),deriv.h));'))
B('B8 sign of support term flipped',('2*s*(L[i]-2*R[i])','(-2)*s*(L[i]-2*R[i])'))
B('B9 s only up to r/2',('Range s(maxGap/2,r.h);','Range s(maxGap/2,max(maxGap/2,r.h/2));'))
B('B10 corona without 221 exception',('if(i==2 && j==2 && k==1)','if(false)'))
B('B11 surplus 1e-3',('frac(1,1000000)','frac(1,1000)'))
B('B12 deficits +5%',('Range loss=i*e+j*f/2','Range loss=(i*e+j*f/2)*frac(10500)'))
