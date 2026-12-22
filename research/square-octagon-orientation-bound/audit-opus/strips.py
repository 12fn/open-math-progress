"""Growth rates of 4.8.8 strips at (x,y)=(1,0) by a partition transfer (mine).
free L : strip of L cells. cyl L : L cells round. cut k : k squares+k octagons per row (last
column keeps only the octagon sides), whose rate^(1/4k) is an upper bound for alpha_0 by face records
(faces of disjoint copies cover all faces). Floating point, for estimates only."""
import sys
def canon(s):
    d={}; return tuple([d.setdefault(t,len(d)) for t in s])
def new(st): return {s+(max(s,default=-1)+1,):c for s,c in st.items()}
def edge(st,i,j):
    o={}
    for s,c in st.items():
        if s[i]==s[j]: continue
        o[s]=o.get(s,0)+c
        t=canon([s[i] if z==s[j] else z for z in s]); o[t]=o.get(t,0)-c
    return o
def drop(st,i):
    o={}
    for s,c in st.items():
        if s.count(s[i])>1:
            t=canon(s[:i]+s[i+1:]); o[t]=o.get(t,0)+c
    return o
def row(st,L,kind):
    fr=['p%d'%x for x in range(L)]
    def N(v):
        nonlocal st; st=new(st); fr.append(v)
    def Ed(a,b):
        nonlocal st; st=edge(st,fr.index(a),fr.index(b))
    def D(v):
        nonlocal st; i=fr.index(v); st=drop(st,i); fr.pop(i)
    for x in range(L):
        S,W,Ee,No=[c+str(x) for c in 'SWEN']
        lastcut=kind=='cut' and x==L-1
        N(S);Ed('p%d'%x,S);D('p%d'%x)
        N(W);Ed(S,W)
        if x: Ed('E%d'%(x-1),W);D('E%d'%(x-1))
        if not lastcut:
            N(Ee);Ed(S,Ee);D(S);N(No);Ed(W,No);Ed(Ee,No)
        else: D(S);N(No);Ed(W,No)
        if kind=='cyl' and x==0: pass
        else: D(W)
        if kind=='cyl' and x==L-1: Ed(Ee,'W0');D(Ee);D('W0')
        elif x==L-1 and not lastcut: D(Ee)
    # reorder frontier
    perm=[fr.index('N%d'%x) for x in range(L)]; o={}
    for s,c in st.items():
        t=canon([s[i] for i in perm]); o[t]=o.get(t,0)+c
    return o
def rate(L,kind,it=60):
    st={tuple(range(L)):1.0}; r=0
    for k in range(it):
        st=row(st,L,kind); z=max(abs(c) for c in st.values()); st={s:c/z for s,c in st.items()}
        if k and abs(z-r)<1e-13*z: break
        r=z
    return z,len(st)
if __name__=='__main__':
    prev=None
    for L in range(1,9):
        z,k=rate(L,'free'); a=z**(1/(4*L)); print('free',L,'states',k,'rate %.9f'%a,'ratio^(1/4) %.9f'%((z/prev)**.25) if prev else '',flush=True); prev=z
    for L in range(2,8): z,k=rate(L,'cyl'); print('cyl',L,'states',k,'rate %.9f'%(z**(1/(4*L))),flush=True)
    for L in range(2,9): z,k=rate(L,'cut'); print('cut',L-1,'states',k,'face-record upper value %.9f'%(z**(1/(4*(L-1)))),flush=True)
