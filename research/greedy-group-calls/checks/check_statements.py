"""The statements and the printed numbers of this page, on small cases, straight from the definition: a state is the
list of the sets of news that the people know, a call gives all its members the union of their sets. Every schedule is followed.
 1 the example with nine people and the example with five people of README.md;
 2 the least number of calls: our form against the formula of Lebensold (as quoted by Williams);
 3 calls of exactly k people: largest total, every greedy sequence, closed form, gap at 2g-2;
 4 calls of at most k people: the same for the corollary.
Refuses python -O."""
import sys
from itertools import combinations
if not __debug__: sys.exit("refusing to run without assertions")
def gr(n,k): g=-(-(n-1)//(k-1)); return g,n-1-(g-1)*(k-1)
def closed(n,k,m):
    "Lemma 3, for m <= 2g-1"
    q=k-1; g,r=gr(n,k)
    if m<g: return n+q*sum(1+t*q for t in range(1,m+1))
    M=max(0,n-1-(m-g+1)*q)
    return n*n-sum(r+q*((i-1)//q) for i in range(1,M+1))
def least(n,k):
    "least number of calls that informs everybody: Lebensold 1973, Kleitman and Shearer 1980, not ours"
    g,r=gr(n,k); return 2*g-2 if g>=r+2 else 2*g-1
total=lambda s:sum(x.bit_count() for x in s)
def call(s,c):
    u=0
    for p in c:u|=s[p]
    t=list(s)
    for p in c:t[p]=u
    return tuple(t)
def play(n,C):
    s=tuple(1<<i for i in range(n)); T=[n]
    for c in C: s=call(s,c); T.append(total(s))
    return s,T
# 1
greedy9=[(0,1,2),(0,3,4),(0,5,6),(0,7,8),(0,1,2),(0,3,4),(0,5,6)]
tidy9=[(0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8)]
s=tuple(1<<i for i in range(9))
for c in greedy9:
    assert total(call(s,c))==max(total(call(s,d)) for d in combinations(range(9),3)),"example: not a greedy sequence"
    s=call(s,c)
assert play(9,greedy9)[1]==[9,15,25,39,57,69,77,81],"example: greedy plan"
assert play(9,tidy9)[1]==[9,15,21,27,45,63,81],"example: tidy plan"
assert [closed(9,3,m) for m in range(8)]==[9,15,25,39,57,69,77,81],"example: closed form"
assert least(9,3)==6 and gr(9,3)==(4,2) and closed(9,3,5)==81-(2+2+4+4),"example: least number"
tie=[(0,1),(2,3),(0,4),(0,2),(4,3)]; s=play(5,tie[:1])[0]
assert play(5,tie)[1][-1]==22==closed(5,2,5),"example with five people: total"
assert total(call(s,tie[1]))<max(total(call(s,d)) for d in combinations(range(5),2)),"example with five people: second call is greedy"
print("examples ok")
# 2
cnt=0
for k in range(2,61):
    for n in range(k,4*k*k+5):
        a=-(-(n-k)//(k-1)); assert least(n,k)==a+max(-(-n//k),a),("least number",n,k); cnt+=1
        g,r=gr(n,k); assert 2*g-2<=least(n,k)<=2*g-1
print("least number of calls: agrees with the published formula in",cnt,"cases")
# 3, 4
st=dict(cases=0,schedules=0,greedy=0,complete=0,lost=0)
def run(n,k,mmax,atmost):
    sizes=range(2,k+1) if atmost else (k,)
    calls=[c for z in sizes for c in combinations(range(n),z)]
    start=tuple(1<<i for i in range(n)); allst={start}; gs={start}; g,r=gr(n,k); lost=[]
    for m in range(1,mmax+1):
        new=set()
        for s in allst:
            for c in calls: new.add(call(s,c)); st['schedules']+=1
        allst=new; ng=set(); full=True
        for s in gs:
            v=[(total(call(s,c)),c) for c in calls]; b=max(v)[0]
            for w,c in v:
                if w==b: ng.add(call(s,c)); full&=len(c)==k; st['greedy']+=1
        gs=ng; best=max(map(total,allst)); gt={total(s) for s in gs}; st['cases']+=1
        assert (best==n*n)==(m>=least(n,k)),("least number",n,k,m)
        if m<=2*g-1: assert gt=={closed(n,k,m)},("closed form",n,k,m,gt)
        if m<least(n,k):
            assert gt=={best},("greedy is best",n,k,m,"best",best,"greedy",gt)
            assert full,("a greedy call with fewer than k people before everybody is informed",n,k,m)
        else:
            st['complete']+=1
            if max(gt)<best: st['lost']+=1; lost.append((n,k,m,best,max(gt)))
        if not atmost and m==2*g-2 and m>=g:
            assert not any(0<n*n-total(s)<r*r for s in allst),("gap at 2g-2",n,k)
    return lost
lost=[]
for n,k,mm in ((2,2,1),(3,2,3),(4,2,5),(5,2,6),(3,3,1),(4,3,3),(5,3,3),(6,3,5),(7,3,4),(5,4,3),(6,4,3),(7,4,3),(6,5,3),(7,6,3)): lost+=run(n,k,mm,False)
assert lost==[(4,2,4,16,15),(5,2,6,25,24),(6,3,4,36,35)],"cases where greedy is not first to inform everybody"
print("exactly k people",st,"greedy behind (n,k,m,best,greedy):",lost)
for x in st: st[x]=0
for n,k,mm in ((3,3,1),(4,3,3),(5,3,3),(6,3,3),(5,4,3),(6,4,3),(6,5,3)): run(n,k,mm,True)
print("at most k people",st)
