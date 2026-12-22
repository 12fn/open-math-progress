from itertools import combinations
K=[[9,8,12,0],[18,4,16,22],[14,0,19,21],[10,8,16,3],[9,14,20,17],[1,8,21,4]]
T=[[(3,9,22),(5,10,20),(0,4,13),(1,11,15),(14,16,23),(7,18,21),(6,12,19),(2,8,17)],
   [(3,13,17),(10,14,22),(4,7,12),(0,5,18),(8,11,20),(1,9,23),(6,16,21),(2,15,19)]]
def trans(row,s):
    return frozenset(3*(x//3)+(x+s)%3 for x in row)
B=[trans(row,s) for row in K for s in range(3)]
B.extend(trans(t,s)|{24+3*k+s} for k,ts in enumerate(T) for t in ts for s in range(3))
B.extend(frozenset([3*i,3*i+1,3*i+2,30]) for i in range(8))
if __name__=='__main__':
    for X in combinations(range(6),3):
        for Y in combinations(range(6,14),4):
            for Z in combinations(range(14,22),4):
                A={x*3+s for x in X+Y+Z for s in range(3)}
                deg=[sum(3*i in B[p] for p in A) for i in range(8)]
                if min(deg)>=4 and max(deg)<=5:
                    A|={i+66 for i,d in enumerate(deg) if d==4}
                    print(sorted(A),[sum(i in B[p] for p in A)for i in range(31)])
                    exit()
