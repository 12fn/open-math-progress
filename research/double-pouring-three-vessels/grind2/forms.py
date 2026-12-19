import itertools,math
def forms(r):
    d=set(itertools.permutations((1,-1,0)))
    for _ in range(r):
        nx=set()
        for v in d:
            for i,j in itertools.permutations(range(3),2):
                w=list(v)
                w[i]=2*v[i]-v[j]
                if max(w)>0>min(w):
                    g=math.gcd(*w)
                    nx.add(tuple(x//g for x in w))
        d|=nx
    return sorted(w for w in d if w>tuple(-x for x in w))
if __name__=='__main__':
    for r in range(1,7):
        d=forms(r)
        print(r,len(d))
        if r<=3: print(d)
