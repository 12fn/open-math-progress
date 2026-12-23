#!/usr/bin/env python3
"""Checks the attachment plans of proof.md, Section 4 (conditions 1 to 5).

usage: check_plans.py [plan files]     default: every file in plans/
       check_plans.py --self-test      damaged plans must be rejected
       check_plans.py --no-reverses    lists the plans that need reversed circles for condition 5

A plan that fails is REJECTED with a reason and the exit code is 1.
Written separately from the C++ search programs. It shares no code with them."""
import os,sys
from collections import Counter
from functools import lru_cache
import numpy as np

HERE=os.path.dirname(os.path.abspath(__file__))
REVERSES=True

class Reject(Exception): pass
def need(ok,why):
    if not ok: raise Reject(why)

class Field:
    """Field with p^e elements. Codes: base-p digits, constant term first. red: low coefficients of the monic polynomial."""
    def __init__(s,p,red):
        e=len(red); s.p,s.e,s.q=p,e,p**e; q=s.q
        dig=np.array([[a//p**i%p for i in range(e)] for a in range(q)]); w=np.array([p**i for i in range(e)])
        s.add=((dig[:,None,:]+dig[None,:,:])%p)@w
        shift=[dig.copy()]                       # shift[i][b] = X^i * b
        for i in range(1,e):
            c=shift[-1]; h=c[:,-1:]; d=np.concatenate([np.zeros((q,1),int),c[:,:-1]],1)
            shift.append((d-h*np.array(red))%p)
        s.mul=(sum(dig[:,None,i:i+1]*shift[i][None,:,:] for i in range(e))%p)@w
        need((s.mul==s.mul.T).all() and all(sorted(r)==list(range(q)) for r in s.mul[1:].tolist()),"not a field")
        s.neg=np.argmin(s.add,1); s.inv=np.array([0]+[int(np.where(r==1)[0][0]) for r in s.mul[1:]])
        need((s.add[np.arange(q),s.neg]==0).all(),"not a field")
    def sub(s,a,b): return s.add[a,s.neg[b]]

def label(F,d,x,y): return y if d==F.q else F.add[x,F.mul[d,y]]

def join(F,d,par):
    """The permutation of Lemma 1 as an array on states x+q*y. Tests the six maps in (2) and that it is a permutation."""
    q=F.q; need(len(par)==7 and all(0<=z<q for z in par),"join parameters are not seven field elements")
    al,be,ga,a,b,c1,c2=par; x=np.tile(np.arange(q),q); y=np.repeat(np.arange(q),q)
    H=[F.add[x,F.mul[s,y]] for s in d]; A,M=F.add,F.mul
    u=M[F.sub(d[2],d[1]),H[0]]; v=M[F.sub(d[1],d[0]),H[2]]
    sq=np.zeros(q,bool); sq[M[np.arange(q),np.arange(q)]]=True
    de=F.sub(A[al,ga],be); h=A[M[de,v],np.where(sq[v],M[a,v],M[b,v])]
    U=A[A[M[al,u],M[be,v]],c1]; V=A[A[M[ga,u],h],c2]
    h3=M[F.inv[F.sub(d[5],d[4])],U]; h5=M[F.inv[F.sub(d[4],d[3])],V]
    yy=M[F.inv[F.sub(d[5],d[3])],F.sub(h5,h3)]; xx=F.sub(h3,M[d[3],yy]); P=xx+q*yy
    for i in range(3):
        for j in range(i+1):
            need(len(np.unique(H[i]*q+H[3+j][P]))==q*q,"a map in (2) is not a bijection")
    need(len(np.unique(P))==q*q,"the join is not a permutation of the states")
    return P

def orbit(P):
    """States in the order of P from state 0. Stops with a rejection unless P is one cycle through all states."""
    P=P.tolist(); seq=[0]; j=P[0]
    while j:
        need(len(seq)<len(P),"the join does not return to state 0")
        seq.append(j); j=P[j]
    need(len(seq)==len(P),"the join is not one cycle")
    return seq

rows={}                                          # order -> developed circles, in the order of rows.txt
for l in open(os.path.join(HERE,"rows.txt")):
    r=list(map(int,l.split())); v=r[0]; m=v-1; need(len(r)==v,"bad row")
    rows.setdefault(v,[]).append([z for j in range(m) for z in [m]+[(c+j)%m for c in r[1:]]])

@lru_cache(None)
def verify_rows(v):
    need(v in rows,"no listed circle of order %d"%v)
    for w in rows[v]:
        L=len(w); need(L==v*(v-1),"row has the wrong length")
        for d in (1,2,3): need(len({(w[i],w[i+d-L]) for i in range(L) if w[i]!=w[i+d-L]})==L,"row is not balanced")

@lru_cache(None)
def two_windows(v,D):
    """Has a listed circle of order v, or its reverse, two disjoint windows with the equality pattern (0,1,2,3,4,5,D)?"""
    verify_rows(v)
    for w0 in rows[v]:
        for w in ((w0,w0[::-1]) if REVERSES else (w0,)):
            L=len(w); A=np.array(w+w[:12])
            for i in range(v):
                f=[w[(i+k)%L] for k in range(6)]
                if len(set(f))<6: continue
                j=(i+np.arange(6,L-5))%L; ok=np.ones(len(j),bool)
                for k in range(6):
                    c=A[j+k]
                    if D[k]<6: ok&=(c==f[D[k]])
                    else:
                        for g in f: ok&=(c!=g)
                for t in j[ok]:
                    if len({int(A[t+k]) for k in range(6)})==6: return True
    return False

def read(name):
    """-> f, a, e, field, directions, join parameters, cuts [(kind,number,six entries)], images"""
    L=[l.split() for l in open(name)]
    try:
        need([z[0] for z in L[:4]]==["PLAN","POLY","DIRS","JOIN"] and L[-1]==["END"],"bad header or no END line")
        f,a,e,ns=map(int,L[0][1:]); p,*red=map(int,L[1][1:]); D=list(map(int,L[2][1:])); par=list(map(int,L[3][1:]))
        cuts=[(z[0],int(z[1]),tuple(map(int,z[2:8]))) for z in L[4:-1]]; img=[int(z[9]) for z in L[4:-1]]
        need(all(len(z)==10 and z[8]=="->" and z[0] in "BG" for z in L[4:-1]),"bad cut line")
    except (ValueError,IndexError): raise Reject("the file cannot be read")
    need(len(cuts)==12*ns,"wrong number of cuts")
    F=Field(p,red); need(F.q==f,"wrong field")
    return f,a,e,F,D,par,cuts,img

def check(name,want=None):
    f,a,e,F,D,par,cuts,img=read(name); k=a+e
    if want: need((f,a,e)==want,"the file name does not match the plan")
    need(6<=a and len(D)==k==len(set(D)) and k<=f+1 and all(0<=x<=f for x in D) and all(x<f for x in D[:6]),"directions")
    seq=orbit(join(F,D[:6],par)); rank={s:i for i,s in enumerate(seq)}
    N=len(cuts); need(sorted(img)==list(range(N)),"A is not a permutation")
    # condition 1
    blocks=[b for T,b,w in cuts if T=='B']; groups=[b for T,b,w in cuts if T=='G']
    need(len(set(blocks))==len(blocks) and all(0<=b<f*f for b in blocks),"condition 1: a state has two block cuts")
    need(0<len(blocks)<f*f,"condition 1: number of block cuts")
    need(sorted(groups)==list(range(k)),"condition 1: a group does not have exactly one group cut")
    # condition 2, on the actual letters (group,label)
    W=[]; core={g:set() for g in range(k)}
    for T,b,w in cuts:
        need(len(set(w))==6 and all(0<=x<(f if T=='G' else k) for x in w),"six different entries")
        W.append([(b,x) for x in w] if T=='G' else [(g,int(label(F,D[g],b%f,b//f))) for g in w])
        for g,x in W[-1]: core[g].add(x)
    for i in range(3):
        for j in range(i+1):
            need(Counter((W[c][i],W[c][3+j]) for c in range(N))==Counter((W[c][i],W[img[c]][3+j]) for c in range(N)),"condition 2: pairs are not kept")
    # condition 3
    bl=sorted((rank[c[1]],i) for i,c in enumerate(cuts) if c[0]=='B'); S=list(range(N))
    for (_,i),(_,j) in zip(bl,bl[1:]+bl[:1]): S[i]=j
    j=S[img[0]]; n=1
    while j: j=S[img[j]]; n+=1
    need(n==N,"condition 3: more than one circle")
    # condition 4
    need(all(len(core[g])<=17 for g in range(a,k)),"condition 4: too many prescribed points in a cut-down group")
    # condition 5
    pats={(6,)*6}|{tuple(min(g,6) for g in w) for T,b,w in cuts if T=='B'}
    for v in range(a,k+1):
        for pat in pats: need(two_windows(v,pat),"condition 5: no two windows with the needed pattern at block size %d"%v)
    return "f=%d a=%d e=%d: %d block cuts of %d states, block sizes %d to %d, at most %d prescribed points in a cut-down group"%(f,a,e,len(blocks),f*f,a,k,max([len(core[g]) for g in range(a,k)]+[0]))

def listed():
    d=os.path.join(HERE,"plans"); return [os.path.join(d,x) for x in sorted(os.listdir(d),key=lambda s:tuple(map(int,s[:-4].split('.'))))]
def key(fn): return tuple(map(int,os.path.basename(fn)[:-4].split('.')))

def self_test():
    """Damages listed plans in ten ways. Every damaged plan must be rejected, and the undamaged ones accepted."""
    import tempfile
    def state(L):  c=[l for l in L if l[0]=='B'][5]; c[1]=str((int(c[1])+1)%int(L[0][1])**2)
    def letters(L): c=[l for l in L if l[0]=='B'][7]; c[3],c[6]=c[6],c[3]
    def images(L): c=[l for l in L if l[0]=='B']; c[2][9],c[9][9]=c[9][9],c[2][9]
    def grouplabel(L):
        c=[l for l in L if l[0]=='G'][1]; c[4]=next(str(x) for x in range(int(L[0][1])) if str(x) not in c[2:8])
    def twice(L): g=[l for l in L if l[0]=='G']; g[0][1]=g[1][1]
    def shift(L): L[3][6]=str((int(L[3][6])+1)%int(L[0][1]))
    def nonperm(L):
        f=int(L[0][1]); L[3][7]=str((int(L[3][7])+1)%f); L[3][4]=str((int(L[3][4])+1)%f)
    def directions(L): L[2][8],L[2][9]=L[2][9],L[2][8]
    def dropped(L):
        L[0][4]=str(int(L[0][4])-1); L[4:]=[l[:9]+[str(int(l[9])-12)] for l in L[16:-1]]+[L[-1]]
    def identity(L):
        for i in range(12): L[4+i][9]=str(i)
    damages=[state,letters,images,grouplabel,twice,shift,nonperm,directions,dropped,identity]
    d=tempfile.mkdtemp(); bad=0
    for base in ("37.33.3","23.21.3","243.18.6"):
        fn=os.path.join(HERE,"plans",base+".txt"); check(fn)
        for f in damages:
            L=[l.split() for l in open(fn)]; f(L); t=os.path.join(d,"plan.txt"); open(t,"w").write('\n'.join(map(' '.join,L))+'\n')
            try: check(t); bad+=1; print("ACCEPTED A DAMAGED PLAN",base,f.__name__)
            except Reject as x: print("  %s, %s: rejected (%s)"%(base,f.__name__,x))
            os.remove(t)
    os.rmdir(d)
    if bad: sys.exit("self-test FAILED")
    print("self-test: all 30 damaged plans are rejected")

def main(argv):
    global REVERSES
    if argv==["--self-test"]: return self_test()
    if argv==["--no-reverses"]:
        REVERSES=False; out=[]
        for fn in listed():
            try: check(fn)
            except Reject as x:
                if "condition 5" not in str(x): raise
                out.append(os.path.basename(fn)[:-4])
        print("without reversed circles %d of %d plans fail condition 5: %s"%(len(out),len(listed()),' '.join(out))); return
    if any(x.startswith('-') for x in argv): sys.exit("unknown option")
    files=argv or listed(); bad=0
    for fn in files:
        try: print("ok  ",check(fn,None if argv else key(fn)),flush=True)
        except Reject as x: bad+=1; print("REJECTED",os.path.basename(fn),"-",x,flush=True)
    if bad: sys.exit("%d of %d plans rejected"%(bad,len(files)))
    print("all %d plans pass"%len(files))
if __name__=="__main__": main(sys.argv[1:])
