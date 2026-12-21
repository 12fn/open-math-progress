from math import comb
def eig(N,k):
    s=[(-1)**(comb(t,k)%2) for t in range(N+1)]
    v={(((1j**N).real.__round__()+1j*(1j**N).imag.__round__()))*((-1)**w)*s[w]*s[N-w] for w in range(N+1)}
    return v.pop() if len(v)==1 else None
for k,D in [(9,16),(17,32),(33,64),(5,8),(3,4)]:
    Ns=[(N,eig(N,k)) for N in range(k,700) if eig(N,k) is not None]
    bad=[N for N,_ in Ns if N%D]
    print(f"k={k} D={D}: Y-eigen lengths count={len(Ns)}, all N%D==0: {not bad}, eigenvalues={set(e for _,e in Ns)}, first={[N for N,_ in Ns[:5]]}")
    miss=[N for N in range(k,700) if N%D==0 and eig(N,k) is None]
    print("   multiples of D in range that are NOT Y-eigen:",miss)
