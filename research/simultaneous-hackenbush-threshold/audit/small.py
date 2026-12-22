from ref import *
import sys
fork=T(B(Rr,B(Rr)))
print("fork",val(fork),game(fork))
n=int(sys.argv[1])
for m,L in enumerate(trees(n)):
    st=dict(count=len(L),above=0,noforce=0,nonposN=0,nonposS=0,draw=0)
    worst=None; mis=0; sd=[];smin=None
    for t in L:
        v=val(t);N,S,W,F,D=game(t)
        assert (N==1)==F
        assert (W>0)==(not D)
        if v>Q(2,3):
            st['above']+=1; st['noforce']+=not F; st['nonposN']+=N<=0; st['nonposS']+=S<=0; st['draw']+=(N==0==S and D)
            if not F and m<=4: print("  noforce",t,v,N,S)
        if v>=1:
            assert W>0
            if all(c>0 for c,_ in t): assert N>0 and S>0
            if smin is None or S<smin[0]: smin=(S,N,v,t)
        if len(t)==1 and v>0 and N<=0:
            if worst is None or v>worst[0]: worst=(v,t)
        if len(t)==1 and v>0: assert (N>0)==(S>0)
        # F formula
        if -1<=v and m<n:
            assert val(((1,t),))==(1+v/2 if v<=0 else 1+v)
        if m<n: assert val(((-1,t),))<0
    print(m,st,"max v of 1-edge-root with N<=0:",worst and worst[0],"min S at v>=1:",smin and tuple(map(str,smin[:3])),flush=True)
