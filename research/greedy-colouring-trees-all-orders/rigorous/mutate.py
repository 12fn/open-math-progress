# Mutation tests: every changed copy must be refused.  python3 mutate.py   (in this folder, after run_all.sh)
import subprocess,random,functools
print=functools.partial(print,flush=True)
W='work/'
C=open(W+'constants.txt').read().split('\n'); Z=open(W+'certificate.txt').read().rstrip('\n').split('\n')
def run(cmd): r=subprocess.run(cmd,capture_output=True,text=True); return r.returncode,(r.stdout+r.stderr).strip().split('\n')
def constants(name,f):
    L=[C[0]]+[' '.join(f(n,l.split())) if l else l for n,l in enumerate(C[1:])]
    open(W+'mc.txt','w').write('\n'.join(L)); rc,o=run([W+'constants',W+'mc.txt','0','184','8000'])
    print('constants:',name,'->','refused' if rc else 'ACCEPTED','|',sum('NOT PROVED' in x for x in o),'inequalities fail |',o[-1][:110])
def sc(j,fac,where=lambda n:True): return lambda n,v:[ (float.fromhex(x)*fac).hex() if i==j+1 and where(n) else x for i,x in enumerate(v)]
constants('unchanged',lambda n,v:v)
constants('all c+_3 times 0.99',sc(1,.99)); constants('all c-_5 times 0.97',sc(7,.97)); constants('all d+_1 times 0.9',sc(10,.9)); constants('all e+_1 times 0.99',sc(14,.99)); constants('one value c+_8 at node 90 times 1.002',sc(3,1.002,lambda n:n==90)); constants('one value e-_2 at node 60 times 0.99',sc(19,.99,lambda n:n==60))
g=C[0].split(); L=[' '.join(g[:2]+[(2.31).hex()])]+C[1:]; open(W+'mc.txt','w').write('\n'.join(L)); rc,o=run([W+'constants',W+'mc.txt','0','184','8000']); print('constants: gamma 2.31 ->','refused' if rc else 'ACCEPTED')
def cert(lines): open(W+'mz.txt','w').write('\n'.join(lines)+'\n')
def rules(name,i,line,ty):
    M=list(Z); M[i]=line; cert(M); k=i-1 if ty=='P' else i-1-8176
    rc,o=run([W+'rules',W+'constants.txt',W+'mz.txt',ty,str(k),str(k+1),'1.08','.008','400','300','2e-4','1.4']); print('rule:',name,'->','refused' if rc else 'ACCEPTED','|',o[1][:150])
def parse(l):
    t=l.split(); n=int(t[3]); p=4; r=[]
    for _ in range(n): w=int(t[p]);k=int(t[p+1]); r.append([w,t[p+2:p+2+k]]); p+=2+k
    return t[:3],r
def show(h,r): return ' '.join(h+[str(len(r))])+''.join('  %d %d %s'%(w,len(K),' '.join(K)) for w,K in r)
rng=random.Random(5)
idx=[i for i in range(1,8177) if parse(Z[i])[0][1:]==['()','((((())(()))))']][0]
h,r=parse(Z[idx]); rules('hard pair unchanged',idx,Z[idx],'P')
r2=[[w,K] for w,K in r]; big=max(range(len(r)),key=lambda q:r[q][0] if len(r[q][1])==2 else 0); oth=[q for q in range(len(r)) if q!=big and len(r[q][1])==2][0]; r2[big][0]-=30000; r2[oth][0]+=30000; rules('hard pair, 3% of the weight moved',idx,show(h,r2),'P')
r2=[[w,K] for w,K in r]; r2[big][0]-=1; rules('sum of weights 1-2^-20',idx,show(h,r2),'P')
r2=[[w,K] for w,K in r]; q1=[q for q in range(len(r)) if len(r[q][1])==1][0]; r2[big][0]-=1; r2[q1][0]+=1; rules('mean number of arms not 2',idx,show(h,r2),'P')
r2=[[w,K] for w,K in r]; r2[big][1]=['()','(((()(())(()))))']; rules('larger tree on the right side',idx,show(h,r2),'P')
ref=0; tot=0
for i in rng.sample(range(1,8177),25):
    h,r=parse(Z[i]); two=[q for q in range(len(r)) if len(r[q][1])==2]
    if len(two)<2: continue
    a,b=two[0],two[1]; r2=[[w,K] for w,K in r]; r2[a][1],r2[b][1]=r2[b][1],r2[a][1]
    M=list(Z); M[i]=show(h,r2); cert(M); rc,o=run([W+'rules',W+'constants.txt',W+'mz.txt','P',str(i-1),str(i),'1.08','.008','400','100','2e-4','1.4']); tot+=1; ref+=rc!=0
print('rule: weights of two terms exchanged in %d random pair rules: %d refused'%(tot,ref))
hard=[l.split()[0] for l in open(W+'byroot.txt')][100]
def canon(s):
    st=[[]]
    for ch in s:
        if ch=='(' : st.append([])
        else:
            k=sorted(st.pop(),key=lambda x:(len(x),x)); st[-1].append('('+''.join(k)+')')
    return st[0][0]
i=[i for i in range(8177,len(Z)) if canon(Z[i].split()[1])==hard][0]; h,r=parse(Z[i]); i0=i; i=[i for i in range(8177,len(Z)) if canon(Z[i].split()[1])==canon('(()(()(())(())))')][0]; h,r=parse(Z[i])
rules('tight root rule unchanged',i,Z[i],'R'); r2=[[w,K] for w,K in r]
if len(r2)>1: r2[0][0]+=100000; r2[1][0]-=100000; rules('tight root rule, 10% of the weight moved',i,show(h,r2),'R')
i=i0; M=Z[:i]+Z[i+1:]; t=M[0].split(); t[1]=str(int(t[1])-1); M[0]=' '.join(t); cert(M)
rc,o=run([W+'deletion',W+'constants.txt',W+'mz.txt','run','0','400000',W+'mh.txt']); print('list: root rule for',hard,'removed ->','refused' if rc else 'ACCEPTED','|',o[1][:120])
