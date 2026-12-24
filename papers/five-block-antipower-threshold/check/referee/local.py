# Referee: period-three local filter; first/second five-block tests on concrete ranges.
import sys
def bad_suffix(w):
    n=len(w)
    for b in range(1,n//5+1):
        if len({w[n-(j+1)*b:n-j*b] for j in range(5)})==5: return True
    return False
def per3(s): return all(s[i]==s[i+3] for i in range(len(s)-3)) and len(set(s))>1
for copies in (3,4,5,6):
    for tail in (0,59):
        pass
    level=[]
    for t in ("001","010","100"):
        s=t*copies; wrong='1' if s[-3]=='0' else '0'; level.append(s+wrong)
    cnt=[]
    for step in range(60):
        good=sum(per3(w[3*copies+1:]) for w in level if len(w)>3*copies+3)
        cnt.append(len(level))
        if step==59: break
        level=[w+c for w in level for c in "01" if not bad_suffix(w+c)]
    print(f"period3 start {3*copies} letters: survivors by added bits {cnt}")
    print("   final all have 59-letter nonconstant period-3 tail:",all(per3(w[-59:]) for w in level))
# interior long period-3 interval: literal check of the hand argument, both mismatches, every phase, L=59..130, and every split actually used
def anti(w): 
    b=len(w)//5; return len({w[i*b:(i+1)*b] for i in range(5)})==5
ok=True
for L in range(59,140):
    b=(L+2+4)//5
    while b%3==0: b+=1
    E=5*b-L
    if not (2<=E<=11 and b-E>=3): sys.exit("FAILED: E")
    for t in ("001","010","100"):
        core=(t*(L//3+1))[:L]
        flip=lambda c:'1' if c=='0' else '0'
        for e1 in range(1,E):
            e2=E-e1
            for m in range(1<<(E-2)):            # all other overhang letters arbitrary
                o=format(m,'b').zfill(E-2) if E>2 else ''
                w=o[:e1-1]+flip(core[2])+core+flip(core[-3])+o[e1-1:]
                if not anti(w): ok=False;print("FAIL",L,t,e1,o)
    if L>75 and E>8: pass
print("interior period-3 hand argument holds literally for L=59..139:",ok)
