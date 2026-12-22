"""Stress-test Sections 4 and 5 on the positive endpoints, not used as a lower bound."""
import json,collections,copy
from verify import require

def graph(pd,mark,bit):
    # Smooth the alternating projection. Each circuit is a region of one color.
    classes=[{i} for i in range(2*len(pd)+1)]
    for i,r in enumerate(pd):
        b=bit^(i==mark)
        for j in (b,b+2):
            u=classes[r[j]]|classes[r[(j+1)%4]]
            for a in u:classes[a]=u
    E=[]
    for i,r in enumerate(pd):
        b=bit^(i==mark)
        E.append(tuple(sorted((min(classes[r[b]]),min(classes[r[b+2]])))))
    a,c=E.pop(mark)
    if (a,c) in E or a==c or any(x==y for x,y in E):return
    left=set();right=set();V={a,c}
    for p,q in E:
        V.update([p,q])
        if a in (p,q):left.add(p+q-a)
        if c in (p,q):right.add(p+q-c)
    paths=sum((x in left and y in right) or (x in right and y in left) for x,y in set(E))
    return len(V),len(left&right),len(E)-len(set(E))+paths

def side(pd,m,x,J):
    white=graph(pd,x,m);black=graph(pd,x,1-m)
    if not white or not black or white[1]:return False
    n=len(pd);v,b,_=black
    minus=sum((d-b)%(2*n)==1 for a,b,c,d in pd)
    a,C=J
    if m:minus=n-minus;a=-a-2*(len(C)-1);C=C[::-1]
    require(abs(C[0])==1 and a-1==v+1-3*minus,'extreme')
    require(white[2]==v-1+C[0]*C[1],'coefficient lemma')
    require(b==1 or n==len(C)+2,'opposite end')
    return True
if __name__=='__main__':
    J=json.load(open('jones.json'))
    cases=collections.Counter()
    mutated=False
    for k,pd,flips in map(json.loads,open('ends.jsonl')):
        if len(flips)!=1:continue
        for m in (0,1):
            if side(pd,m,flips[0],J[k]):
                cases[len(pd),m]+=1
                if not mutated:
                    bad=copy.deepcopy(J[k]);bad[1][-2 if m else 1]+=1
                    try:side(pd,m,flips[0],bad)
                    except ValueError as e:print('rejected',e);mutated=True
                    else:raise ValueError('changed coefficient accepted')
    require(mutated,'empty test')
    print(sum(cases.values()),'eligible sides',sorted(cases.items()))
