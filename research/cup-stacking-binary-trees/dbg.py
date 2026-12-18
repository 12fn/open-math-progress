import sys, itertools
import mixgen as M
S=M.load_base(['base/K3_h*.json','sched/K3_h*.json'])
for v in S: S[v].sort(key=lambda s:(s[0],-min(s[1])/sum(s[1])))
h=int(sys.argv[1])
for d in range(h%2,12,2):
    v0=(h-d)//2
    avail=[s for s in range(6) if S.get(v0+s)]
    print('d',d,'v0',v0,'avail',[(v0+s,S[v0+s][0][0],S[v0+s][0][1]) for s in avail])
    Eall=M.edge_list(v0,6,d)
    st={s:S[v0+s][0] for s in avail}
    l=max(st[s][0] for s in avail)
    y={s:[c<<(l-st[s][0]) for c in st[s][1]] for s in avail}
    ref=sum(y[avail[0]]); yhat={s:[c/ref for c in y[s]] for s in avail}
    for N in (1,2,3,4,5,6):
        L0=l+N
        E=[e for e in Eall if e[0] in avail and e[2] in avail and e[4]>=L0+1]
        r=M.lp_free(E,avail,yhat) if E else None
        print('   N',N,'L0',L0,'edges',len(E),'of',len(Eall),'minlev',min(e[4] for e in Eall),'lp',None if r is None else (round(r[0],4),{s:round(t*2**N,2) for s,t in r[1].items()}))
