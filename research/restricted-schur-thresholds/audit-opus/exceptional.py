from schur_search import colourable, P
for l in (5,6,7,8):
    k=l; n=P(l,k)
    for mode in ('exact',):
        t=n
        while colourable(l,k,t,mode)[0]: t+=1
        print(f"l=k={l}: P={n}, exact S_2(k;l)={t} (excess {t-n})",flush=True)
