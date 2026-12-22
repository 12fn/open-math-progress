# repaired hole rule for the case "one even-row queen E, one even-column queen, the latter in an odd row"
from steps import attacks,place,T
for n in(5,7,9,11):
    k=(n+1)//2; c=0; badrule=0
    for Q0,p in place(n,k*k-2):
        for q in(Q0,T(Q0)):
            ev=[s for s in q if s[0]%2==0]; ec=[s for s in q if s[1]%2==0]
            if len(ev)!=1 or len(ec)!=1 or ec[0][0]%2==0: continue
            E,(R,C)=ev[0],ec[0]
            P={(y,x) for y in range(2,n,2) for x in range(1,n+1)}-q   # no horizontal pawns at all: worst case
            for r in(R-1,R+1):
                if not 1<=r<=n: continue
                good=0
                for h in(C-1,C+1):
                    if (r,h)==E: continue
                    aligned=(E[0]-R)*(h-C)==(E[1]-C)*(r-R) and (E[0]-R)*(r-R)>0
                    a=[z for z in attacks(n,q,P-{(r,h)}) if z[0][0]!=z[1][0]]
                    if aligned: badrule+=bool(a); assert a in ([],[tuple(sorted((E,(R,C))))])
                    else: assert not a; good+=1
                assert good; c+=1
    print(n,'cases',c,'repair always works; unrepaired choice fails',badrule)
