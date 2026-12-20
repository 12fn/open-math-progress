#!/usr/bin/env python3
"""Local verifier for the two chain recurrences, sharp bounds and constructions.
No search modules or graph packages. Each cell is verified as a set cover on C6.
"""
from itertools import combinations
from math import inf
from pathlib import Path
from collections import defaultdict
import sys
import json

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

LETTERS = 'SAR'
RIM = set(range(6))
IN = (0,5)
OUT = {'S':(2,3), 'A':(1,2), 'R':(3,4)}
STATES = ['uu','uc','cu','cc','xc','cx','xx']
EDGES = [{i,(i+1)%6} for i in RIM]

def subsets(ind):
    for k in range(7):
        for p in combinations(RIM,k):
            selected = set(p)
            if ind and any(edge<=selected for edge in EDGES):
                continue
            covered = selected.copy()
            for edge in EDGES:
                if edge&selected:
                    covered.update(edge)
            yield selected,covered

def status(pair,sel,cov):
    return ''.join('x' if v in sel else 'c' if v in cov else 'u' for v in pair)

def left_cap(ind,states):
    opt = dict.fromkeys(states,inf)
    for s,d in subsets(ind):
        if RIM-d <= set(IN):
            key = status(IN,s,d)
            opt[key]=min(opt[key],len(s))
    return tuple(opt.values())

def extend(ind,states,side,suffix):
    # side is empty for the last hexagon. A 'c' from the past may
    # be covered again. A 'u' must receive coverage inside this cell.
    result = dict.fromkeys(states,inf)
    for s,d in subsets(ind):
        if side:
            key = status(side,s,d)
            cost = len(s-set(IN)) + suffix[states.index(key)]
        else:
            cost = len(s-set(IN))
        for state in states:
            if any((state[j]=='x')!=(v in s) for j,v in enumerate(IN)):
                continue
            old = {v for v,r in zip(IN,state) if r=='c'}
            if RIM <= old | d | set(side):
                result[state] = min(result[state],cost)
    return tuple(result.values())

def verify_local(cert,ind):
    states = STATES[:-1] if ind else STATES
    left = left_cap(ind,states)
    last = extend(ind,states,(),())
    require(left==((inf,2,2,2,2,2) if ind else (2,2,2,2,2,2,3)), 'left cap')
    require(last==((2,2,2,2,1,1) if ind else (2,2,2,2,1,1,1)), 'right cap')
    # Compare each printed matrix against the action on tropical unit vectors.
    for x in LETTERS:
        rows = cert['single_cell']['A' if x=='R' else x][ind]
        perm = [0,2,1,3,5,4,6] if x=='R' else list(range(7))
        require(len(rows)==len(states) and all(len(r)==len(states) for r in rows),'dimensions')
        for j in range(len(states)):
            basis = [0 if k==j else inf for k in range(len(states))]
            col = extend(ind,states,OUT[x],basis)
            enc = ''.join('-' if c==inf else str(c) for c in col)
            require(enc==''.join(rows[perm[k]][perm[j]] for k in range(len(states))),
                    f'matrix {x}, column {j}')
    # The two terminal leaves together cost at least four. This verifies
    # the prefix part of the hand lower bound, ignoring the join constraints.
    v = (4,)*len(states)
    for x,row in zip('SSRA', (['6666554','8776666','8888777','9999988'],
                              ['666655','877766','888878','999999'])[ind]):
        v = extend(ind,states,OUT[x],v)
        require(v==tuple(map(int,row)),'fork prefix bound')
    require(min(a+b for a,b in zip(left,v))==10+ind,'fork lower bound')
    require(all(len(s)>=2 for s,c in subsets(ind) if RIM-set(IN)<=c),'terminal leaf bound')
    labels = {}
    moves = cert['moves'].copy()
    if ind:
        moves.update(cert['independent_changes'])
        del moves['T']
    for name,row in cert['vectors']:
        if ind and (name=='T' or row=='2110000'):
            continue
        require(len(row)==7,'bad vector length')
        vec=tuple(-1 if x=='-' else int(x) for x in row[:len(states)])
        require(vec not in labels,'duplicate vector')
        labels[vec]=name
    require(set(labels.values())==set(moves),'unused/missing labels')
    require(labels[tuple(t-1 for t in last)]=='0','wrong initial vector')
    for vec,label in labels.items():
        require(min(a+b for a,b in zip(vec,left))==2,'normalization')
        require(len(moves[label])==3,'move count')
        for x,entry in zip(LETTERS,moves[label]):
            actual=extend(ind,states,OUT[x],vec)
            nxt=tuple(v-1-int(entry.endswith('+')) for v in actual)
            require(labels.get(nxt)==entry.removesuffix('+'),
                    f'wrong transition from {label} vector {vec} on {x}')
    print('independent' if ind else 'ordinary',len(labels),'vectors, all transitions verified')
    return moves

def mirror(p):
    return p.translate(str.maketrans('ABLR','BARL'))

def verify_product(cert,g,i):
    def run(pair,letters):
        a,b=pair
        ga=ib=0
        for x in letters:
            col=LETTERS.index(x)
            aa,bb=g[a][col],i[b][col]
            ga+=int(aa.endswith('+'))
            ib+=int(bb.endswith('+'))
            a,b=aa[0],bb[0]
        return a+b,ga,ib
    prices={}
    for p,z in cert['prices'].items():
        require(len(p)==2 and len(z)==2 and all(type(k)==int and k>=-1 for k in z),'price')
        require(p not in prices,'duplicate reflected row')
        prices[p]=prices[mirror(p)]=z
    require(prices['00']==[0,0],'start price')
    tight=defaultdict(set)
    failures=set()
    for p,ps in prices.items():
        for x in LETTERS:
            q,ga,ib=run(p,x)
            require(q in prices,'unpriced pair')
            for j,k in enumerate((7,8)):
                slack = ps[j]+1-k*(ib-ga)-prices[q][j]
                if slack<0:
                    failures.add((k,p,x,q,slack))
                if j==1 and slack==0:
                    tight[q].add((p,x))
    require(failures=={(8,'0A','R','BC',-1),(8,'0B','A','AC',-1)},'potential inequality')
    preds={'0A':{('D0','A')}, 'D0':{('T0','S')}, 'T0':{('CC','S')},
           'CC':{('AA','R'),('BB','A')}, 'AA':{('00','A'),('A0','A')}}
    for p,edges in preds.items():
        require(tight[p]==edges,'wrong tight predecessors')
        require(tight[mirror(p)]=={(mirror(r),x.translate(str.maketrans('AR','RA')))
                                   for r,x in edges},'reflected tight predecessors')
    print('Both bounds verified locally on',len(prices),'pairs, including tight predecessors.')
    u=cert['general_block']
    v=cert['free_block']
    require((u,v)==('ARSSAR','ARSSASA'),'construction code')
    require(run('00',u)==run('BC','S'+u)==('BC',1,2),'unrestricted repeat')
    require(run('00',v)==run('BC','S'+v)==('AC',1,2),'positive block')
    require(run('AC','SRASSRSR')==('BC',1,2),'negative block')
    for p in prices:
        require(run(p,'S')[1:]==(0,0),'padding')
    require(run('00','ARSSA')==('0A',1,1),'four-turn prefix')
    for p,q,last in [('0A','0B','R'),('0B','0A','A')]:
        require(run(p,'S')==(q,0,0) and run(p,last)[1:]==(0,1),'parity')
    # Separate count of how many turns are needed for a first mismatch.
    potential={'00':0,'AA':1,'BB':1,'CC':2,'T0':2,'D0':2,'LL':3,'RR':3,
               '0A':3,'0B':3,'DD':4}
    for p,t in potential.items():
        for x in LETTERS:
            q,a,b=run(p,x)
            if t+(x!='S')<4:
                require(a==b and potential[q]<=t+(x!='S'),'three-turn invariant')
    # A lone hexagon and the angular classifications in the two forbidden words.
    for ind in (False, True):
        require(min(len(s) for s,d in subsets(ind) if d==RIM)==2,'one cell')
    for x in ['ARSSAR','ARSSRA','RASSAR','RASSRA']:
        require(run('00',x)[1:]==(1,2),'pictured patterns')
    print('Construction steps, parity and three-turn invariant verified.')

def printed(cert):
    # A transcription check on the main tables in the paper proof.
    s=Path(__file__).with_name('proof.md').read_text()
    sections=s.split('~~~text')
    matrices=sections[2].split('~~~')[0].strip().splitlines()[2:]
    for j,state in enumerate(STATES):
        expected=[state]+[cert['single_cell'][x][m][j] for m in range(1+int(j<6)) for x in 'AS']
        require(matrices[j].split()==expected,'printed single cell')
    table=s.split('| State | Ordinary vectors |')[1].splitlines()[2:10]
    for row in table:
        name,vs,*moves=[x.strip(' $') for x in row.strip('|').split('|')]
        require(moves==cert['moves'][name],'printed moves')
        require(vs.replace('−','-').split(', ')==[r for k,r in cert['vectors'] if k==name],
                'printed vectors')
    prices={}
    for line in sections[4].split('~~~')[0].strip().splitlines()[1:]:
        fields=iter(line.split())
        for name in fields:
            prices[name]=[int(next(fields)),int(next(fields))]
    require(prices==cert['prices'],'printed potentials')
    print('Printed matrices, moves, vectors and potentials agree.')

def check(path):
    cert=json.loads(path.read_text())
    g=verify_local(cert,False)
    i=verify_local(cert,True)
    verify_product(cert,g,i)
    printed(cert)

if __name__=='__main__':
    try:
        check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('tables.json'))
    except (KeyError,TypeError,IndexError,ValueError) as err:
        sys.exit(f'REJECT: {err}')
