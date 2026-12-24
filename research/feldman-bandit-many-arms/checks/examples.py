"""The examples of README.md and proof.md, straight from the definition, with exact fractions.
Every strategy is tried: a strategy names an arm (or "stop", if allowed) for every possible list of earlier results.
usage: python3 examples.py               all examples; every number is asserted
       python3 examples.py tree OUT      the same examples as integer cases for check_tree.cpp
       python3 examples.py claim NAME    claims that the rule is best in a case where it is not; must end with an AssertionError
                                         NAME: pair-prior, varying-number, stopping, one-win-exactly, second-likeliest"""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as Q
from itertools import product
from math import lcm
STOP='stop'

class Game:
    """prior: {set of good arms: probability}; good, bad: {result: probability}; the value is P(goal(sum of the results))."""
    def __init__(s,m,n,prior,good,bad,goal,stopping=False):
        s.m,s.n,s.prior,s.good,s.bad,s.goal,s.stopping=m,n,{frozenset(k):Q(v) for k,v in prior.items()},good,bad,goal,stopping
        s.results=sorted(set(good)|set(bad),reverse=True)
        for law in (s.prior,good,bad): assert sum(law.values())==1 and all(x>=0 for x in law.values()),'not a probability law'
        s.histories=[h for t in range(n) for h in product(s.results,repeat=t)]
    def law(s,arm,S): return s.good if arm in S else s.bad
    def joint(s,strat,h):
        """for every set S of good arms: P(S and the list of results starts with h), if strat is used"""
        out={}
        for S,p in s.prior.items():
            for t,x in enumerate(h): p*=s.law(strat[h[:t]],S).get(x,Q(0))
            out[S]=p
        return out
    def value(s,strat,h=()):
        """P(history h and goal reached in the end)"""
        if len(h)==s.n or strat[h]==STOP: return sum(s.joint(strat,h).values()) if s.goal(sum(h)) else Q(0)
        return sum(s.value(strat,h+(x,)) for x in s.results)
    def p_good(s,strat,h):
        w=s.joint(strat,h); t=sum(w.values())
        return [sum(v for S,v in w.items() if a in S)/t for a in range(1,s.m+1)] if t else None
    def follows(s,strat,rank=0,h=()):
        """does strat, whenever it plays, play an arm most likely to be good? (rank=1: the second place in the list, ties counted)"""
        if len(h)==s.n or strat[h]==STOP: return True
        p=s.p_good(strat,h)
        if p is None: return True
        if p[strat[h]-1]!=sorted(p,reverse=True)[rank]: return False
        return all(s.follows(strat,rank,h+(x,)) for x in s.results)
    def strategies(s):
        moves=list(range(1,s.m+1))+([STOP] if s.stopping else [])
        for c in product(moves,repeat=len(s.histories)): yield dict(zip(s.histories,c))
    def solve(s,rank=0):
        """best value; value of the rule (every tie choice must give the same; stopping, if allowed, is used as well as possible); best value for each first arm; counts"""
        best=None; first={}; rule={}; total=top=0
        for z in s.strategies():
            v=s.value(z); total+=1
            if best is None or v>best: best,top=v,0
            top+=v==best; first[z[()]]=max(first.get(z[()],v),v)
            if s.follows(z,rank):
                key=tuple(z[h] for h in s.histories) if not s.stopping else z[()]
                rule[key]=max(rule.get(key,v),v)
        vals=set(rule.values())-({s.value({h:STOP for h in s.histories})} if s.stopping else set())
        assert len(vals)==1,('ties in the rule give different values',vals)
        return dict(best=best,rule=vals.pop(),first={a:v for a,v in first.items() if a!=STOP},total=total,top=top)

WIN={1:Q(3,4),0:Q(1,4)}; LOSE={1:Q(1,4),0:Q(3,4)}
CHANCE={1:Q(1,2),2:Q(1,3),3:Q(1,6)}
two_wins=lambda t:t>=2
one_win=lambda t:t>=1
ONE_GOOD=Game(3,3,{(j,):p for j,p in CHANCE.items()},WIN,LOSE,two_wins)
ONE_BAD=Game(3,3,{tuple(i for i in CHANCE if i!=j):p for j,p in CHANCE.items()},WIN,LOSE,two_wins)
SURE={1:Q(1),0:Q(0)}
bad_pair={(1,3):3,(2,3):3,(1,4):1,(2,4):1,(3,4):1}
PAIR=Game(4,2,{tuple(i for i in range(1,5) if i not in B):Q(w,9) for B,w in bad_pair.items()},SURE,{1:Q(2,3),0:Q(1,3)},one_win)
VARYING=Game(3,2,{(1,2):Q(1,3),(1,3):Q(1,3),(2,):Q(1,6),(3,):Q(1,6)},SURE,{1:Q(0),0:Q(1)},one_win)
def stopping(allowed): return Game(2,2,{(1,):Q(2,3),(2,):Q(1,3)},{2:Q(2,3),-1:Q(1,3)},{1:Q(1,3),-1:Q(2,3)},one_win,allowed)
EXACT=Game(3,2,{(j,):p for j,p in CHANCE.items()},WIN,LOSE,lambda t:t==1)
GAMES={'one-good':ONE_GOOD,'one-bad':ONE_BAD,'no-stopping':stopping(False),'pair-prior':PAIR,'varying-number':VARYING,'stopping':stopping(True),'one-win-exactly':EXACT}

def show(name,r): print(f"{name}: best {r['best']}, rule {r['rule']}, best by first arm "+', '.join(f'{a}: {v}' for a,v in sorted(r['first'].items()))+f"; {r['total']} strategies tried, {r['top']} reach the best value")
def rule_is_best(r): assert r['rule']==r['best'],f"the rule is not best: {r['rule']} against {r['best']}"
RULE={():1,(1,):1,(0,):2,(1,1):1,(1,0):1,(0,1):2,(0,0):3} # the rule in the example; the plays after two wins or two losses do not matter

def main():
    # three machines, one good
    G=ONE_GOOD; r=G.solve(); show('three machines, one good, three plays, two wins wanted',r); rule_is_best(r)
    assert (r['best'],r['first'],r['total'],r['top'])==(Q(9,16),{1:Q(9,16),2:Q(35,64),3:Q(15,32)},3**7,9)
    # the nodes of the tree in the picture
    R=RULE; assert G.follows(R) and G.value(R)==Q(9,16)
    P={h:G.p_good(R,h) for h in G.histories}
    assert P[()]==[Q(1,2),Q(1,3),Q(1,6)] and P[(1,)]==[Q(3,4),Q(1,6),Q(1,12)] and P[(0,)]==[Q(1,4),Q(1,2),Q(1,4)]
    assert P[(1,0)]==[Q(1,2),Q(1,3),Q(1,6)] and P[(0,1)]==[Q(1,8),Q(3,4),Q(1,8)]
    W=lambda h:sum(G.joint(R,h+(1,)).values())/sum(G.joint(R,h).values())
    assert [W(h) for h in ((),(1,),(0,),(1,0),(0,1))]==[Q(1,2),Q(5,8),Q(1,2),Q(1,2),Q(5,8)]
    assert Q(1,2)*(Q(5,8)+Q(3,8)*Q(1,2))==Q(13,32) and Q(1,2)*Q(1,2)*Q(5,8)==Q(5,32) and Q(13,32)+Q(5,32)==Q(9,16)
    ends={h:sum(G.joint(R,h).values()) for h in ((1,1),(1,0,1),(1,0,0),(0,1,1),(0,1,0),(0,0))}
    assert list(ends.values())==[Q(5,16),Q(3,32),Q(3,32),Q(5,32),Q(3,32),Q(1,4)]
    # only the plays after two wins or after two losses are free
    assert all([z[h] for h in ((),(1,),(0,),(1,0),(0,1))]==[1,1,2,1,2] for z in G.strategies() if G.value(z)==Q(9,16))
    stay=[G.value({h:a for h in G.histories}) for a in (1,2,3)]; assert stay==[Q(1,2),Q(37,96),Q(13,48)]
    print('  always the same machine:',*stay)
    second=G.solve(rank=1)
    print('  always the second in the list:',second['rule']); assert second['rule']==Q(11,32)
    # three machines, one bad
    G=ONE_BAD; r=G.solve(); show('three machines, one bad, three plays, two wins wanted',r); rule_is_best(r)
    assert (r['best'],r['first'],r['total'])==(Q(3,4),{1:Q(67,96),2:Q(47,64),3:Q(3,4)},3**7)
    # the rule fails
    G=PAIR; r=G.solve(); show('four arms, two bad, unequal pairs, two plays, one win wanted',r)
    assert (r['best'],r['rule'],r['total'])==(1,Q(80,81),4**3) and r['first'][1]==r['first'][2]==1 and r['first'][4]==Q(80,81)
    anyz={h:1 for h in G.histories}; assert G.p_good(anyz,())==[Q(5,9),Q(5,9),Q(2,9),Q(6,9)]
    lost=G.p_good({(): 4,(1,):1,(0,):1},(0,)); assert lost==[Q(2,3)]*3+[0]
    assert G.value({():1,(1,):2,(0,):2})==1
    G=VARYING; r=G.solve(); show('three arms, number of good arms varies, two plays, one win wanted',r)
    assert (r['best'],r['rule'],r['total'])==(1,Q(5,6),3**3) and G.p_good({h:1 for h in G.histories},())==[Q(2,3),Q(1,2),Q(1,2)]
    assert G.value({():2,(1,):3,(0,):3})==1
    G=GAMES['stopping']; r=G.solve(); show('two arms, two plays, stopping allowed, final fund at least 1 wanted',r)
    assert (r['best'],r['rule'],r['first'],r['total'])==(Q(20,27),Q(19,27),{1:Q(19,27),2:Q(20,27)},3**4)
    a=dict.fromkeys(G.histories,STOP); a.update({():1,(-1,):1}); b=dict(a); b.update({():2})
    assert G.p_good(a,(-1,))==[Q(1,2),Q(1,2)] and G.p_good(b,(-1,))==[Q(4,5),Q(1,5)] and G.value(a)==Q(19,27) and G.value(b)==Q(20,27)
    assert [sum(G.joint(z,(-1,)).values()) for z in (a,b)]==[Q(4,9),Q(5,9)]
    r=GAMES['no-stopping'].solve(); show('the same without stopping',r); rule_is_best(r); assert r['best']==Q(2,3) and set(r['first'].values())=={Q(2,3)}
    G=EXACT; r=G.solve(); show('three machines, one good, two plays, exactly one win wanted',r)
    assert (r['best'],r['rule'])==(Q(5,8),Q(7,16))
    print('examples ok')

def tree(path):
    with open(path,'w') as out:
        for G in GAMES.values():
            r=G.solve(); D=lcm(*(x.denominator for law in (G.good,G.bad) for x in law.values())); H=lcm(*(p.denominator for p in G.prior.values()))
            lo=G.n*min(G.results+[0]); hi=G.n*max(G.results); scale=D**G.n*H
            row=[G.m,G.n,len(G.results),*G.results,*(int(D*G.good.get(x,0)) for x in G.results),*(int(D*G.bad.get(x,0)) for x in G.results),lo,hi,*(int(G.goal(t)) for t in range(lo,hi+1)),1,int(G.stopping),len(G.prior)]
            for S,p in G.prior.items(): row+=[sum(1<<(a-1) for a in S),int(p*H)]
            assert (r['best']*scale).denominator==1==(r['rule']*scale).denominator
            print(*row,int(r['best']*scale),int(r['rule']*scale),file=out)

if __name__=='__main__':
    a=sys.argv[1:]
    if not a: main()
    elif len(a)==2 and a[0]=='tree': tree(a[1])
    elif len(a)==2 and a[0]=='claim' and a[1] in ('pair-prior','varying-number','stopping','one-win-exactly'): rule_is_best(GAMES[a[1]].solve())
    elif a==['claim','second-likeliest']: rule_is_best(ONE_GOOD.solve(rank=1))
    else: sys.exit(__doc__)
