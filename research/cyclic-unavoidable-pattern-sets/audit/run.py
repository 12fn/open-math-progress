from crit import *
from collections import Counter
A=sys.argv[1]
random.seed(7)
# 1. criterion both directions
def hosts(k,N): return [frozenset(windows((1,)+t,k)) for n in range(k,N+1) for t in itertools.permutations(range(2,n+1))]
for k,N in((2,7),(3,8)):
    S=Sys(k);H=set(hosts(k,N));u=0
    for m in range(2**len(S.pats)):
        F={p for i,p in enumerate(S.pats) if m>>i&1}
        a,b=decide(S,F,True); u+=a
        if a: assert all(h&F for h in H)
        else:
            c,sz=b; assert not windows(c,k)&F and k<=len(c)<=2*(k-1)*sz
    print(f'k={k}: all {2**len(S.pats)} sets, {u} unavoidable; every failing set has a built circle within 2db; no circle n<={N} avoids a passing one')
S=Sys(4);H=set(hosts(4,8));cn=Counter();mx=0
for _ in range(30000):
    m=random.randint(4,14);F=set(random.sample(S.pats,m)) if random.random()<.5 else {random.choice([r[i:]+r[:i] for i in range(4)]) for r in S.reps}|set(random.sample(S.pats,random.randint(0,6)))
    a,b=decide(S,F,True);cn[a]+=1
    if a: assert all(h&F for h in H)
    else: c,sz=b; assert not windows(c,4)&F and len(c)<=6*sz; mx=max(mx,len(c))
print('k=4 random sets',dict(cn),'longest built circle',mx)
S5=Sys(5);cn=Counter();mx=0
for _ in range(3000):
    F={random.choice([r[i:]+r[:i] for i in range(5)]) for r in S5.reps}|set(random.sample(S5.pats,random.randint(0,60)))
    a,b=decide(S5,F,True);cn[a]+=1
    if not a: c,sz=b; assert not windows(c,5)&F and len(c)<=8*sz; mx=max(mx,len(c))
print('k=5 random sets',dict(cn),'longest built circle',mx)
# 2. every survivor certified, exhaustive transversal check k=4
s4=open('sets4.txt').read().split();s5=open('sets5.txt').read().split()
allc=[''.join(c) for c in itertools.product('0123',repeat=6)]
assert sorted(c for c in allc if decide(S,S.code(c))[0])==s4
for c in allc:
    a,b=decide(S,S.code(c),True)
    if not a: assert not windows(b[0],4)&S.code(c)
print('k=4: criterion on all 4096 codes gives exactly the 44; all 4052 others have built circles')
assert all(decide(S5,S5.code(c))[0] for c in s5); print('k=5: all',len(s5),'survivors certified individually')
cn=Counter(decide(S5,S5.code(''.join(random.choice('01234') for _ in range(24))))[0] for _ in range(4000)); print('k=5 random transversals',dict(cn))
# survivors at 7 not at 8 : criterion must fail on all
s7=set(open(sys.argv[2]).read().split())-set(s5); assert not any(decide(S5,S5.code(c))[0] for c in s7); print('k=5: all',len(s7),'survivors of length 7 only fail the criterion')
# 3. orbits
def enc(S,F):
    o=[]
    for r in S.reps:
        i=[i for i in range(S.k) if r[i:]+r[:i] in F]; assert len(i)==1; o.append(str(i[0]))
    return ''.join(o)
def orb(S,c):
    F=S.code(c);k=S.k;rev=lambda p:p[::-1];co=lambda p:tuple(k+1-x for x in p)
    return {enc(S,G) for G in (F,{rev(p) for p in F},{co(p) for p in F},{co(rev(p)) for p in F})}
for S_,ss,f in((S,s4,'classes4.txt'),(S5,s5,'classes5.txt')):
    seen=set();cnt=Counter()
    for c in ss:
        if c in seen:continue
        o=orb(S_,c);assert o<=set(ss);seen|=o;cnt[len(o)]+=1
    print('k',S_.k,'orbit sizes',dict(cnt))
    un=set();n=0
    for l in open(A+'/'+f):
        t=l.split()
        if not t or not t[0].isdigit(): print('skip line',l.strip()[:60]);continue
        c=t[0].zfill(len(S_.reps));o=orb(S_,c);assert len(o)==int(t[1]) and not o&un;un|=o;n+=1
        cert=t[2] if len(t)==3 else ''.join(t[2:]); assert len(cert)==2*len(S_.V),cert
        sg={v:cert[2*i] for i,v in enumerate(S_.V)};rk={v:cert[2*i+1] for i,v in enumerate(S_.V)}
        F=S_.code(c)
        for C,E in S_.comps(F):
            if not E:continue
            s=E and {sg[v] for v in C};assert len(s)==1 and s<=set('+-')
            for w in E:
                a=sorted(w[:-1])[int(rk[S_.pre[w]])-1];b=sorted(w[1:])[int(rk[S_.suf[w]])-1]
                assert b>=a if s=={'+'} else b<=a
    assert un==set(ss);print('  author file',f,n,'orbits, union equals my list, all certificates valid')
# 4. printed table details
M=[[0]*4 for _ in range(4)]
for c in s4:M[int(c[0])][int(c[-1])]+=1
print('first/last digit matrix',M)
print('component sizes',Counter(tuple(sorted((len(C) for C,E in S.comps(S.code(c))),reverse=True)) for c in s4))
print('comp signs (3,3):',Counter(tuple(sorted(x[1] for x in decide(S,S.code(c))[1])) for c in s4 if sorted(len(C) for C,E in S.comps(S.code(c)))==[3,3]))
for S_,ss in((S,s4),(S5,s5)):
    k=S_.k;T={enc(S_,{p for p in S_.pats if p[i]==v}) for i in range(k) for v in(1,k)};print('k',k,'Thm 6.1 sets',len(T),T<=set(ss),'= orbits' , T==orb(S,'000000')|orb(S,'101033') if k==4 else '')
