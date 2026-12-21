"""Automatic exact-slice (CAD) component count of det DF=0 for equal strengths, h=1.
Root counts and event isolation are exact; the index of a merging pair is read from slices
taken within 1e-7 of the event. Usage: python contours_auto.py"""
import sympy as sp
from sympy import Rational as R
import cad_critical as cc
x,t=cc.x,cc.t
def slices(N,s):
    p=sp.Poly(N.as_expr().subs(x,s),t).sqf_part()
    return [float(i[0][0]) for i in p.intervals(eps=R(1,10**12)) if i[0][1]>0]
def comps(w,a):
    N=cc.build(w,a); N0=sp.Poly(N.as_expr().subs(t,0),x)
    disc=sp.Poly(sp.discriminant(N.as_expr(),t),x)
    ev=[]
    for f,_ in sp.factor_list((disc*N0).as_expr())[1]: ev+=[i[0] for i in sp.Poly(f,x).intervals(eps=R(1,10**16))]
    ev.sort(); assert all(p[1]<=q[0] for p,q in zip(ev,ev[1:]))
    d=R(1,10**7); par={}; axis=set()
    def find(z):
        while par[z]!=z: z=par[z]
        return z
    prev=[];nid=0
    for k,(lo,hi) in enumerate(ev):
        A=slices(N,lo-d); B=slices(N,hi+d); assert len(A)==len(prev),(A,prev)
        la,lb=len(A),len(B)
        if la==lb: new=prev[:]                                   # non-real / t<0 event
        else:
            big=A if la>lb else B; ids=prev[:]
            if abs(la-lb)==1: idx=[0]
            else:
                assert abs(la-lb)==2; m=min(range(len(big)-1),key=lambda i:big[i+1]-big[i]); idx=[m,m+1]
            if la>lb:
                if len(idx)==1: axis.add(prev[0])
                else: par[find(prev[idx[0]])]=find(prev[idx[1]])
                new=[z for i,z in enumerate(prev) if i not in idx]
            else:
                new=prev[:]; fresh=nid; nid+=1; par[fresh]=fresh
                if len(idx)==1: axis.add(fresh)
                for i in idx: new.insert(i,fresh)
        prev=new
    assert not prev
    roots={find(z) for z in par}; ax={find(z) for z in axis}
    return len(ax)+2*len(roots-ax)
for a,ws in ((3,(30,34,39,R(399,10),R(401,10),45,80)),(R(9,4),(R(37,2),22,24,25,40)),(5,(78,90,R(1035,10),105,200))):
    A_=a*a+1
    print('a=%s A=%s'%(a,A_),[('w/A=%.3f'%float(w/A_),comps(w,a)) for w in map(R,ws)],flush=True)
