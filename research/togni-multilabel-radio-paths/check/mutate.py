#!/usr/bin/env python3
"""Mutation tests for the certificates: every mutant is given to both checkers; verdicts must agree, and the
structural mutants (bound lowered, state deleted, weight changed, mask changed) must be rejected by both.
phi +-1 mutants may legitimately survive (slack); for those we only require agreement and report the kill rate."""
import subprocess, random, sys, os, tempfile
random.seed(20261218)
here=os.path.dirname(os.path.abspath(__file__))
def verdicts(path):
    a=subprocess.run([sys.executable,os.path.join(here,'check1.py'),path],capture_output=True,text=True)
    b=subprocess.run([os.path.join(here,'check2'),path],capture_output=True,text=True)
    return a.returncode==0, b.returncode==0
def run(cert,nphi):
    L=open(cert).read().rstrip('\n').split('\n'); h=L[0].split(); N=int(L[1].split()[1])
    K=int(h[1]); res={}
    def test(name,lines,must_reject):
        with tempfile.NamedTemporaryFile('w',suffix='.cert',delete=False,dir=os.environ.get('TMPDIR','/tmp')) as f:
            f.write('\n'.join(lines)+'\n'); p=f.name
        v=verdicts(p); os.unlink(p)
        r=res.setdefault(name,[0,0,0])   # tested, rejected-by-both, disagreements
        r[0]+=1
        if v[0]!=v[1]: r[2]+=1
        if not v[0] and not v[1]: r[1]+=1
        if must_reject and (v[0] or v[1]): print("  !! mutant accepted:",name,v)
    assert verdicts(cert)==(True,True)
    # bound lowered: p -> p-1
    h2=h[:]; h2[5]=str(int(h[5])-1); test('p-1',[' '.join(h2)]+L[1:],True)
    # weight changed
    for j in range(9,len(h)):
        h2=h[:]; h2[j]=str(int(h[j])+1); test('weight+1',[' '.join(h2)]+L[1:],True)
    # state deleted
    for _ in range(5):
        i=random.randrange(2,2+N); test('state deleted',[L[0],f'states {N-1}']+L[2:i]+L[i+1:],True)
    # mask changed
    for _ in range(5):
        i=random.randrange(2,2+N); t=L[i].split(); j=random.randrange(K); t[j]=str(int(t[j])^1); test('mask bit flipped',L[:i]+[' '.join(t)]+L[i+1:],True)
    # phi +-1 and phi +-big
    for d,name in ((1,'phi+1'),(-1,'phi-1'),(1000,'phi+1000')):
        for _ in range(nphi):
            i=random.randrange(2,2+N); t=L[i].split(); t[K]=str(int(t[K])+d); test(name,L[:i]+[' '.join(t)]+L[i+1:],d==1000)
    print(cert)
    for k,(a,b,c) in res.items(): print(f"   {k:18s} tested {a:3d}  rejected by both {b:3d}  checker disagreements {c}")
    return all(c==0 for a,b,c in res.values())
ok=True
for cert,nphi in ((os.path.join(here,'../cert/k3_bottom.cert'),23),(os.path.join(here,'../cert/k2_bottom.cert'),17),(os.path.join(here,'../cert/k4_bottom.cert'),40)):
    ok&=run(cert,nphi)
print("ALL MUTATION CHECKS CONSISTENT" if ok else "DISAGREEMENT FOUND"); sys.exit(0 if ok else 1)
