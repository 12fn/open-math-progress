#!/usr/bin/env python3
"""Search for periodic block certificates for star 5-edge-colourings of GP(n,k).

Model: the infinite graph GP(inf,k) has vertices u_i, v_i (i in Z) and edges
  rim   R_i = u_i u_{i+1},  spoke S_i = u_i v_i,  inner C_i = v_i v_{i+k},
each carrying the *label* i.  A word X of length m over triples (r,s,c) defines the
m-periodic colouring R_i -> X[i mod m].r etc.

We look for a base word A (length a) and words B_n (length n) such that
  * the periodic colourings A^inf and B_n^inf are star edge colourings of GP(inf,k);
  * B_n[m] = A[m mod a] for 0 <= m < P  (P = 8k = twice the walk radius 4k) when n >= P.
SAT via CaDiCaL.  Output is JSON; nothing here is trusted: see check1.py / check2.py.
"""
import sys, subprocess, itertools, json, os
CAD="cadical"  # any CaDiCaL binary
C=5
def walks(k):
    """all non-backtracking 4-walks (as sequences of edge labels (kind,offset)) from (side,0), and 2-walks."""
    def nb(v):
        side,i=v
        if side==0: return [((0,i+1),('R',i)),((0,i-1),('R',i-1)),((1,i),('S',i))]
        return [((1,i+k),('C',i)),((1,i-k),('C',i-k)),((0,i),('S',i))]
    W4=set(); W2=set()
    for side in (0,1):
        v0=(side,0)
        for v1,e1 in nb(v0):
            for v2,e2 in nb(v1):
                if v2==v0: continue
                W2.add((e1,e2))
                for v3,e3 in nb(v2):
                    if v3==v1: continue
                    for v4,e4 in nb(v3):
                        if v4==v2: continue
                        W4.add((e1,e2,e3,e4))
    return sorted(W2),sorted(W4)
class Enc:
    def __init__(s): s.nv=0; s.cl=[]; s.vars={}
    def var(s,key,c):
        if key not in s.vars:
            s.vars[key]=s.nv; s.nv+=C
            b=s.vars[key]
            s.cl.append([b+c2+1 for c2 in range(C)])
            for c1 in range(C):
                for c2 in range(c1+1,C): s.cl.append([-(b+c1+1),-(b+c2+1)])
        return s.vars[key]+c+1
def encode(enc,k,name,length,alias):
    """constraints making word `name` of given length a valid periodic colouring. alias(kind,pos)->key"""
    W2,W4=walks(k)
    for j in range(length):
        key=lambda e: alias(name,e[0],(j+e[1])%length)
        for e1,e2 in W2:
            k1,k2=key(e1),key(e2)
            assert k1!=k2 or True
            for c in range(C): enc.cl.append([-enc.var(k1,c),-enc.var(k2,c)])
        for q in W4:
            ks=[key(e) for e in q]
            for a_ in range(C):
                for b_ in range(C):
                    if a_==b_: continue
                    enc.cl.append([-enc.var(ks[0],a_),-enc.var(ks[2],a_),-enc.var(ks[1],b_),-enc.var(ks[3],b_)])
def solve(enc,tag):
    fn=f"/tmp/sp_{tag}_{os.getpid()}.cnf"
    with open(fn,"w") as f:
        f.write(f"p cnf {enc.nv} {len(enc.cl)}\n")
        for c in enc.cl: f.write(" ".join(map(str,c))+" 0\n")
    r=subprocess.run(["nice",CAD,"-q",fn],capture_output=True,text=True)
    os.remove(fn)
    if "s SATISFIABLE" not in r.stdout: return None
    vals=set(int(x) for line in r.stdout.splitlines() if line.startswith("v") for x in line.split()[1:] if int(x)>0)
    return {key:next(c for c in range(C) if b+c+1 in vals) for key,b in enc.vars.items()}
def word(model,name,length):
    return [[model[(name,kd,i)] for kd in "RSC"] for i in range(length)]
if __name__=="__main__":
    k=int(sys.argv[1]); a=int(sys.argv[2]); nmin=int(sys.argv[3]); out=sys.argv[4]
    P=8*k
    enc=Enc(); encode(enc,k,"A",a,lambda nm,kd,i:(nm,kd,i))
    m=solve(enc,"A")
    if m is None: print("no base word of length",a); sys.exit(1)
    A=word(m,"A",a); print("A =",A,flush=True)
    res={"k":k,"a":a,"P":P,"A":A,"B":{}}
    for n in range(nmin,P+a):
        enc=Enc()
        def alias(nm,kd,i,n=n):
            if n>=P and i<P: return ("A",kd,i%a)
            return (nm,kd,i)
        encode(enc,k,"B",n,alias)
        if n>=P:
            for (nm,kd,i),col in m.items():
                enc.cl.append([enc.var((nm,kd,i),col)])
        mm=solve(enc,f"B{n}")
        if mm is None: print("n =",n,"UNSAT with this A"); res["B"][str(n)]=None; continue
        mm.update(m)
        B=[[mm[alias("B",kd,i)] for kd in "RSC"] for i in range(n)]
        res["B"][str(n)]=B; print(n,"ok",flush=True)
    json.dump(res,open(out,"w"))
