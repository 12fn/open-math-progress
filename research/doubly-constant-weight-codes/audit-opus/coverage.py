# Which first lengths do the paper's own lemmas (hypotheses as printed) cover?
L67={3,5,7,9,11,13,15,17,19,21,25,29,33,37}
pbd_exc=set(range(11,20,2))|{23}|set(range(27,34,2))|{39}
pbd_pos={43,51,59,71,75,83,87,95,99,107,111,113,115,119,139,179}
ex68={23,27,29,33,39,43,51,59,75,83,87,95,99,107,139,179}; other68={71,111,113,115,119}
def cov(n1,sound):
    if n1==1 or n1 in L67: return True
    m=(n1+1)//2 if n1%4==1 else (n1-1)//2   # m=2t+1, n1=4t+1 or 4t+3
    if m>=21 and m not in ex68 and (not sound or m in other68 or m not in pbd_exc|pbd_pos): return True
    if m in {39,43,51,59,75,99,107,139,179}: return True
    return m in {83,87,95} and n1%4==1
printed=[23,27,31,35,39,45,47,53,55,57,59,65,67,165,175,191]
for s in (False,True):
    u=[n for n in range(1,5001,2) if not cov(n,s)]
    print('lemmas as stated' if not s else 'lemmas minus uses of a PBD that Theorem 2.6 excludes',u); print('   in this list, not printed:',sorted(set(u)-set(printed)),' printed, not in list:',sorted(set(printed)-set(u)))
# rows reachable from paper ingredients: GDD 16^5 a^1 [b^1] from TD(6 or 7,16), e=w=1, one odd group
ok=lambda m:2*m+1 in L67|{1}
print({v:[c for c in [(a,b) for a in range(0,17) for b in range(0,a+1)] if 80+sum(c)==(v-1)//2 and all(map(ok,c)) and sum(x%2 for x in c)<=1] for v in (165,167,175,191)})
