import sys
def load(name): return {int(l.split()[0]): list(map(int,l.split()[1:])) for l in open(f"../certificates/{name}.txt")}
for fn, (a,b) in [("brute_u.out",("A264614","A264616")),("brute_s.out",("A264615","A264617"))]:
    L = open(fn).read().split("\n"); L=[x for x in L if x]
    ca, cb = load(a), load(b)
    for i in range(0,len(L),2):
        r3 = list(map(int,L[i].split())); r4=list(map(int,L[i+1].split()))
        n = r3[0]
        print(fn, n, a, "OK" if r3[1:]==ca[n] else f"MISMATCH {r3[1:]} vs {ca[n]}", b, "OK" if r4[1:]==cb[n] else f"MISMATCH {r4[1:]} vs {cb[n]}")
