"""Standalone exhaustive verification of bonus sums and cut lower bounds."""
from sys import argv
from pathlib import Path
from collections import Counter
from itertools import product

def insist(p, desc):
    if not p:raise ValueError(desc)

def inputs():
    data={}
    for row in Path('instances.txt').read_text().splitlines():
        name,n,interval,*es=row.split()
        k=int(name)
        n=int(n)
        lo,hi=map(int,interval.split('<'))
        insist(k not in data and len(set(es))==len(es) and 0<lo<hi<=n,'bad input')
        E=[tuple(map(int,e)) for e in es]
        insist(all(0<=i<j<n for i,j in E),name)
        data[k]=(n,2**lo,2**hi,E)
    return data

def verify(line,data):
    name,cut,scale,*products=line.split()
    k=int(name)
    n,L,U,E=data[k]
    r=len(products)
    insist(L<=r<U,name+' term count')
    a,b=map(int,scale.split(','))
    insist(a or b,name+' zero scale')
    # Expand directly into Gaussian integers, with the first factor most significant.
    vec=[(0,0)]*(2**n)
    for item in products:
        c,d,word=item.split(',')
        c,d=int(c),int(d)
        insist((c or d) and len(word)==n, name+' malformed term')
        partial=[(0,c,d)]
        for ch in word:
            more=[]
            for ix,x,y in partial:
                if ch!='1':more.append((2*ix,x,y))
                if ch in '1+':more.append((2*ix+1,x,y))
                elif ch=='-':more.append((2*ix+1,-x,-y))
                elif ch=='i':more.append((2*ix+1,-y,x))
                elif ch=='j':more.append((2*ix+1,y,-x))
                else:insist(ch=='0','bad letter')
            partial=more
        for ix,x,y in partial:
            u,v=vec[ix]
            vec[ix]=u+x,v+y
    for amp,z in zip(vec,product([0,1],repeat=n),strict=True):
        sign=(-1)**sum(z[i]*z[j] for i,j in E)
        insist(amp==(a*sign,b*sign),name+' amplitude mismatch')
    # Distinct binary patterns of edges across the cut give orthogonal rows.
    A=set(map(int,cut))
    B=set(range(n))-A
    insist(len(A)==len(cut) and 2**len(A)==L and A<=set(range(n)),name+' cut size')
    both=E+[(j,i) for i,j in E]
    for pattern in product([0,1],repeat=len(A)):
        if any(pattern):
            S={i for i,d in zip(sorted(A),pattern) if d}
            insist(any(sum((i,j) in both for i in S)%2 for j in B), name+' singular cut')
    return k,(n,L,U,r)

def prior_cycles(data):
    def cycle(order):
        return {tuple(sorted((int(i),int(j)))) for i,j in zip(order,order[1:]+order[:1])}
    for k,order in [(8,'01342'),(40,'0153462'),(288,'018643572')]:
        insist(set(data[k][3])==cycle(order),'cycle mismatch')
    f={e for e in data[19][3] if 0 not in e}
    nbr=[i for i in range(1,6) if tuple(sorted((3,i))) in f]
    from itertools import combinations
    insist(f.symmetric_difference(combinations(nbr,2))==cycle('12534'),'pentagon mismatch')

def main():
    data=inputs()
    prior_cycles(data)
    rows=Path(argv[1] if len(argv)>1 else 'certificates/batch.txt')
    cnt=Counter()
    index=['class,n,cut_lower,old_upper,certified_upper,exact_by_cut']
    seen=set()
    for line in rows.read_text().splitlines():
        i,entry=verify(line,data)
        insist(i not in seen,'duplicate')
        seen.add(i)
        cnt[entry]+=1
        n,low,old,r=entry
        index.append(f'{i},{n},{low},{old},{r},{int(low==r)}')
    insist(index==Path('certificates/bounds.csv').read_text().splitlines(),'bounds.csv mismatch')
    insist(len(data)==932 and set(data)-seen=={574,578,582,583,584},'coverage')
    insist(sum(c for (_,l,_,r),c in cnt.items() if l==r)==407,'exact total')
    print('n, lower, old upper, certified upper -> count')
    for key in sorted(cnt):print(key,'->',cnt[key])
    print(len(seen),'improvements,',sum(c for (_,l,_,r),c in cnt.items() if l==r),'exact')
    print('omitted:',sorted(set(data)-seen))
if __name__=='__main__':main()
