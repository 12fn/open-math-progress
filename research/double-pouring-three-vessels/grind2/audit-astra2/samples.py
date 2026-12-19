from literal import witness,brute,gap,safe
from data import records,choices,data
from random import Random
from math import gcd
import subprocess,sys
rng=Random(774021)
def run(states):
    text=''.join('%d %d %d %d\n'%row for row in states)
    result=subprocess.check_output(['./actual'],input=text,text=True)
    hits=[int(s) for s in result.splitlines()]
    assert len(hits)==len(states)
    return hits
def batch(states,label):
    if not states:return
    hits=run(states)
    assert all(hits),(label,states[hits.index(0)])
    print(label,len(states),'M range',min(x[0] for x in states),max(x[0] for x in states),flush=True)
def prime(x):
    for p in base:
        if p*p>x:return True
        if x%p==0:return False
    return True
def fits(row,bad,q,B):
    l,r,a,p,d=row
    return l*B<=10000*q<=r*B and a%q and all((q-b*B)%h for h,b in bad)
def triple(row,q,B,e):
    a,p,d=row[2:]
    n=q<<e
    return B.bit_length()-1+e,n,a,witness(n,a,p,d)
def newprime(B):
    while True:
        q=rng.randrange(5*B+1,28*B//5+1,2)
        if prime(q):return q

if __name__=='__main__':
    base=[]
    for i in range(3,1<<20,2):
        if prime(i):base.append(i)
    assert len(base)==82024
    groups={}
    for e,f,i,row,bad in records():
        if row[3]:groups.setdefault((f,i),[]).append((row,bad))
    small=[]
    for _ in range(2400):
        m=rng.randrange(1,10)
        n=rng.randrange(5*2**m+1,28*2**m//5+1)
        a,b=sorted(rng.sample(range(1,n),2))
        small.append((m,n,a,b-a))
    want=[int(brute((a,b,n-a-b),m+1)) for m,n,a,b in small]
    assert run(small)==want
    print('matched brute force',len(want),'safe',sum(want),flush=True)
    for f,start,end in [('chains',9,30),('more',30,37),('last',37,38)]:
        rows=groups[f,-1]
        states=[]
        for j in range(start,end):
            B=1<<j
            for _ in range(36 if j<37 else 220):
                q=newprime(B)
                opts=[row for row,bad in rows if fits(row,bad,q,B)]
                if not opts:continue
                row=rng.choice(opts)
                e=rng.randrange(max(0,12-j),min(18,55-j))
                states.append(triple(row,q,B,e))
        batch(states,f)
        for m,n,a,b in rng.sample(states,5):assert safe(n,a,b,m)
    for q,f in [(1438594603,'chains'),(5368983043,'more'),(687200855947,'last')]:
        assert prime(q)
        B=1<<(q.bit_length()-3)
        opts=[row for row,bad in groups[f,-1] if fits(row,bad,q,B)]
        batch([triple(opts[0],q,B,e) for e in [0,3,11]],str(q))
    B=1<<37
    rows=groups['chains',-1]+groups['more',-1]+groups['last',-1]
    states=sorted(set(triple(row,gap,B,11) for row,bad in rows if row[0]*B<=10000*gap<=row[1]*B))
    passed=[state for state,ok in zip(states,run(states)) if ok]
    print('gap direct',len(states),'safe',len(passed),passed[:3],flush=True)
    for e,f in enumerate(['affine','five','six','seven','eight','nine','ten'],4):
        a=2**(e-2)
        states=[]
        m0=[30,35,36,37,38,44,45][e-4]
        for i,(A,b,mu) in enumerate(data(e)['CASES']):
            for m in range(m0+(mu-m0)%4,55,4):
                B=1<<(m-e)
                q=A*B//(a*a)+(b>>e)
                opts=[row for row,bad in groups.get((f,i),[]) if gcd(q,row[2])==1 and fits(row,bad,q,B)]
                if opts:states.append(triple(rng.choice(opts),q,B,e))
        batch(states,'replacement '+f)
        table={(q,mu):opts for q,mu,opts in choices(e)}
        states=[]
        for i in range(32 if e<10 else 10):
            m=rng.randrange(m0,55)
            B=1<<(m-e);q=newprime(B)
            C,h=rng.choice(table[q%(5*a),m%4])
            state=(m,4*a*q,a,(4*C*q+h)//5)
            states.append(state)
        hits=run(states)
        print('primary',e,'attempts',len(hits),'unsafe',len(hits)-sum(hits),flush=True)
        assert all(hits)
    for f in ['edge','wide']:
        opts=[]
        for _ in range(200):
            B=1<<37
            q=rng.randrange((55999*B+9999)//10000,28*B//5+1)|1
            if q*5>=28*B:continue
            rows=[row for row,bad in groups[f,-1] if gcd(row[2],q)==1 and fits(row,bad,q,B)]
            if rows:opts.append(triple(rng.choice(rows),q,B,11))
        batch(opts,f)
