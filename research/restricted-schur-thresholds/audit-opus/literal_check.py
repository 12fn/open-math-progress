from schur_search import colourable, P
for l in (3,4,5,6):
    for k in range(l, l+4):
        n=P(l-1,k)
        a=colourable(l,k,n-1,'literal')[0]; b=colourable(l,k,n,'literal')[0]
        print(f"literal l={l} k={k}: S_lit = P(l-1,k)={n}? [n-1]colourable={a} [n]colourable={b}; P(l,k)={P(l,k)}",flush=True)
