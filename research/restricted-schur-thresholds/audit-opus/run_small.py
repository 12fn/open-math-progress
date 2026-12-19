import sys, time
from schur_search import colourable, P, check_colouring
l=int(sys.argv[1]); ks=[int(a) for a in sys.argv[2].split(',')]; modes=sys.argv[3].split(',')
for k in ks:
    for mode in modes:
        n=P(l,k)
        t=time.time()
        a,col,_=colourable(l,k,n-1,mode)
        if a: assert check_colouring(l,k,col,mode)
        b,col2,st=colourable(l,k,n,mode)
        if b: assert check_colouring(l,k,col2,mode)
        print(f"l={l} k={k} mode={mode} N={n} [N-1]colourable={a} [N]colourable={b} nodes={st['nodes']} t={time.time()-t:.1f}s",flush=True)
