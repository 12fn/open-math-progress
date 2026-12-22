"""Standalone proof checker. Python 3 standard library only."""
import json
import sys
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

def require(test, message):
    if not test:
        raise ValueError(message)

def read_vector(entries, lower):
    table={}
    for x,y,u,v in entries:
        require(all(type(i) is int and i>=0 for i in (x,y,u,v)), 'natural numbers required')
        require(max(x,y)<=2 and (x!=y or (not lower and x==2)), 'bad configuration')
        require((x,y) not in table, 'duplicate')
        table[x,y]=F(u,12),F(v,12)
    require(table, 'empty row')
    return table

# Concrete configurations, paid actions given by cost polynomials c + t*w.
zero=(0,0)
def serve(pair,page):
    if page in pair:
        yield pair,zero
    else:
        yield (page,pair[1]),(1,0)
        yield (pair[0],page),(0,1)

def labels(online, offline):
    return tuple(online.index(x) if x in online else 2 for x in offline)

# L, A, B use endpoint values. C, T, D, E use value and right derivative.
def checks(case, on, off, before, after):
    lo,hi,intercept,slope={
        'L':(1,F(5,3),2,0),
        'A':(1,F(5,3),2,0),
        'B':(F(5,3),3,F(3,4),F(3,4)),
        'C':(3,None,F(3,4),F(3,4)),
        'D':(F(5,3),None,F(3,4),F(3,4)),
        'T':(3,None,1,F(2,3)),
        'E':(3,None,1,F(2,3))
    }[case]
    c=on[0]-intercept*off[0]
    t=on[1]-intercept*off[1]-slope*off[0]
    q=-slope*off[1]
    def value(w):return c+t*w+q*w*w
    v=(value(lo),value(hi) if hi is not None else t+2*q*lo)
    if case in 'LBCT':
        require(case not in 'CT' or q==0,'nonlinear lower ray')
        v=tuple(-x for x in v)
    return all(a>=b+x for a,b,x in zip(before,after,v))

def lower(case,rows):
    require(rows, 'empty graph')
    word={'C':[0,1],'T':[0,0,1,0,1]}.get(case)
    tables=[read_vector(row,True) for row,_,_ in rows]
    count=0
    for i,(_,cheap,dear) in enumerate(rows):
        for action,(online,cost) in enumerate(serve((0,1),2)):
            j=(cheap,dear)[action]
            require(type(j) is int, 'bad edge')
            if word and word[i%len(word)]!=action:
                require(j==-1,'off-phase')
                continue
            require(0<=j<len(rows) and (not word or j%len(word)==(i+1)%len(word)),'missing successor')
            for end,pot in tables[j].items():
                require(any(labels(online,post)==end and (case not in 'CT' or pay[1]==0)
                            and checks(case,cost,pay,prior,pot)
                            for start,prior in tables[i].items()
                            for post,pay in serve(start,2)), f'{case} missing witness {i} {action} {end}')
                count+=1
    print(case,len(rows),'rows,',count,'backward obligations')

def upper(case,rows,word):
    tables=[read_vector(row,False) for row in rows]
    require(len(rows)==len(word),'bad period')
    count=0
    # Among the two online pages, two comparator pages and request, at most five names.
    for i,a in enumerate(word):
        for pair in permutations(range(5),2):
            for request in range(5):
                choices=list(serve((0,1),request))
                post,cost=choices[-1 if len(choices)==1 else a]
                j=(i+(cost!=zero))%len(word)
                for end,pay in serve(pair,request):
                    require(checks(case,cost,pay,tables[i][labels((0,1),pair)],
                                   tables[j][labels(post,end)]),f'{case} failed {i} {pair} {request} {end}')
                    count+=1
    print(case,len(rows),'phases,',count,'concrete transitions')

def verify(data):
    a,b,c,d,e,f,g=data
    for case,rows in zip('LBCT',[a,b,c,g]):lower(case,rows)
    for case,rows in zip('ADE',[d,e,f]):upper(case,rows,[0,0,1,0,1] if case=='E' else [0,1])

if __name__=='__main__':
    verify(json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'certificate.json').read_text()))
