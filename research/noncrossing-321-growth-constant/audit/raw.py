# definition only: every multiset permutation, full post-hoc test. n<=5 (113400 words for n=5)
from itertools import combinations
def perms(cnt,L,pre):
    if len(pre)==L: yield tuple(pre); return
    for x in range(1,len(cnt)):
        if cnt[x]:
            cnt[x]-=1; pre.append(x)
            yield from perms(cnt,L,pre)
            pre.pop(); cnt[x]+=1
def ok(w):
    for a,b,c in combinations(w,3):
        if a>b>c: return False
    for a,b,c,d in combinations(w,4):
        if a==c and b==d and a!=b: return False
    return True
print(sum(1 for _ in perms([0]+[2]*5,10,[])),'words at n=5');print([sum(ok(w) for w in perms([0]+[2]*n,2*n,[])) for n in range(1,6)])
