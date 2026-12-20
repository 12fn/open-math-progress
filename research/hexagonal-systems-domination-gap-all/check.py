#!/usr/bin/env python3
"""Finite proof checker, independent of discovery and of Lean. Uses the standard library."""
import json
from itertools import product
from pathlib import Path
import subprocess
import sys

PORTS = ('uu', 'uc', 'cu', 'cc', 'xc', 'cx', 'xx')
# Vertices around the hexagon are x,a,b,c,d,y. Each value is a list of exit edges.
EXITS = {'E': (), 'A': ((1,2),), 'S': ((2,3),), 'R': ((3,4),), 'F': ((1,2),(3,4))}
EDGES = {(j,(j+1)%6) for j in range(6)}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def choices(independent, letter, port):
    """Enumerate the 64 subsets of the cycle, including the incoming edge."""
    exits = EXITS[letter]
    for bits in product((False,True), repeat=6):
        take = {j for j in range(6) if bits[j]}
        if any((v in take) != (tag == 'x') for v,tag in zip((0,5),port)):
            continue
        if independent and any({a,b} <= take for a,b in EDGES):
            continue
        covered = {v for v,tag in zip((0,5),port) if tag == 'c'}
        for a,b in EDGES:
            if {a,b} & take:
                covered.update((a,b))
        if covered.union(*exits) != set(range(6)):
            continue
        tags = ['x' if v in take else 'c' if v in covered else 'u' for v in range(6)]
        out = tuple(PORTS.index(tags[a]+tags[b]) for a,b in exits)
        yield len(take-{0,5}), out

def check_mode(m, independent):
    labels = m['labels']
    require(labels == ('0ABCLRDablr' if independent else '0ABCTLRD'), 'labels')
    ports = PORTS[:6 if independent else 7]
    group = {}
    for name,*v in m['profiles']:
        require(name in labels and len(v)==len(ports) and all(type(x)==int for x in v),
                'malformed vector')
        require(min(v[3:6])==0 and tuple(v) not in group, 'normalization or duplication')
        group[tuple(v)] = name
    require(set(group.values())==set(labels) and len(group)==(34 if independent else 12),
            'missing vectors')
    transitions = {}
    for z,exits in EXITS.items():
        opts = [list(choices(independent,z,s)) for s in ports]
        for children in product(group,repeat=len(exits)):
            row = [min(w+sum(v[t] for v,t in zip(children,out)) for w,out in options)
                   for options in opts]
            charge = min(row[3:6])
            residual = tuple(x-charge for x in row)
            require(residual in group,'vectors not closed')
            key = z+''.join(group[v] for v in children)
            result = [group[residual],charge]
            require(transitions.setdefault(key,result)==result,'ambiguous transition')
    for v,name in group.items():
        # Root x,y have no previous neighbors. Both may be selected only in ordinary mode.
        finish = min(v[j]+s.count('x') for j,s in enumerate(ports) if s in ('uu','xc','cx','xx'))
        require(finish==int(name!='C'),'bad closing cost')
    require(transitions['E']==['0',1], 'tip')
    require(m['unary']==[[transitions[z+a] for z in 'ASR'] for a in labels], 'wrong unary table')
    require(m['binary']==[[transitions['F'+a+b] for b in labels] for a in labels],
            'wrong binary table')
    return transitions

def check_potential(data):
    g,i = data['modes']
    tg,ti = check_mode(g,False),check_mode(i,True)
    X,Y = g['labels'],i['labels']
    P = data['p']
    require(len(P)==len(X) and all(len(r)==len(Y) and all(type(x)==int and x>=0 for x in r) for r in P),
            'potential dimensions or types')
    Q = data['q']
    require(len(Q)==len(X) and all(len(r)==len(Y) and all(type(x)==int and x>=0 for x in r) for r in Q),
            'second potential')
    def q(a,b):
        return Q[X.index(a)][Y.index(b)]
    def p(a,b):
        return P[X.index(a)][Y.index(b)]
    pairs = list(product(X,Y))
    for a,b in pairs:
        require(p(a,b) >= 1+7*(int(b!='C')-int(a!='C')), 'root inequality')
    for t,labels in [(tg,X),(ti,Y)]:
        for a in labels:
            state,cost=t['S'+a]
            require(cost+int(state!='C')==2,'leaf root')
    checks=0
    for z,exits in EXITS.items():
        for children in product(pairs,repeat=len(exits)):
            a,c = tg[z+''.join(x for x,y in children)]
            b,d = ti[z+''.join(y for x,y in children)]
            require(7*(d-c)+p(a,b) <= 1+sum(p(x,y) for x,y in children),
                    f'potential fails at {z} {children}')
            require(8*(d-c)+3*int(z=='F')+q(a,b) <= 2+sum(q(x,y) for x,y in children),
                    f'second potential fails at {z} {children}')
            checks+=1
    require(checks==8009,'case count')
    print('Checked 46 profiles, 2 tips, 138 unary and 1300 binary vector updates.')
    print('Checked 8009 inequalities per potential plus root conditions.')
    # Check the cyclic witness, with the tree evaluated from the tip outward.
    for t,expected in [(tg,('B',8)),(ti,('0',9))]:
        require(t['S0']==['0',1], 'padding')
        for start in {'0',expected[0]}:
            state,cost=start,0
            for z in 'RASSRAS':
                state,c=t[z+state]
                cost+=c
            require((state,cost)==expected,'block')
        require(t['R0']==['B',1] and t['AB']==t['F00']==['C',2], 'terminal substitution')

    for z,other,end in [('X','B','A'),('Y','A','B')]:
        for t,starts,dest,total in [(tg,['0',other],end,8),(ti,['0'],'0',9)]:
            for state in starts:
                cost=0
                for ch in z+'SS'+z+'S':
                    if ch=='S':
                        state,e=t['S'+state]
                    else:
                        state,e=t['F'+(state+'0' if ch=='X' else '0'+state)]
                        cost+=1
                    cost+=e
                require((state,cost)==(dest,total),'branched block')

def render(data):
    lines=[]
    def item(v):
        return ''.join(str(x) if x>=0 else '-' for x in v)
    for m in data['modes']:
        labels=m['labels']
        lines.append('     A  S  R | '+'  '.join(labels)+'   profiles')
        for a,u,f in zip(labels,m['unary'],m['binary']):
            def cells(row):
                return ' '.join(f'{b}{c}' for b,c in row)
            rows = ' '.join(item(v) for b,*v in m['profiles'] if b==a)
            lines.append(f'{a}   {cells(u)} | {cells(f)}  {rows}')
        lines.append('')
    lines.append('     '+'  '.join(data['modes'][1]['labels']))
    for a,row in zip(data['modes'][0]['labels'],data['p']):
        lines.append(a+'   '+' '.join(f'{v:2d}' for v in row))
    lines.append('')
    lines.append('     '+'  '.join(data['modes'][1]['labels']))
    for a,row in zip(data['modes'][0]['labels'],data['q']):
        lines.append(a+'   '+' '.join(f'{v:2d}' for v in row))
    return '\n'.join(lines)

def input_text(data):
    fields=[]
    for mode in data['modes']:
        for table in ['unary','binary']:
            for row in mode[table]:
                for state,charge in row:
                    fields.append(f"{mode['labels'].index(state)} {charge}")
    return '\n'.join(fields)+'\n'

def check_census(data,path):
    result=subprocess.run(['./census'],input=input_text(data),capture_output=True,
                          check=True,text=True,timeout=300)
    require(result.stdout==path.read_text(), 'census mismatch')
    summaries=[]
    rows=[line.split() for line in result.stdout.split("# all words")[0].splitlines()[3:]]
    for n in range(1,16):
        counts=[0,0,0]
        branched=0
        for a,b,g,i,k,_ in rows:
            if int(a)==n:
                gap=int(i)-int(g)
                require(0<=gap<3, 'unexpected gap')
                counts[gap]+=int(k)
                if int(b)>0 and gap>0:
                    branched+=int(k)
        require(max(d for d,k in enumerate(counts) if k)==(n-1)//7, 'maximum')
        summaries.append('| '+' | '.join(map(str,[n,sum(counts),*counts,branched]))+' |')
    print('Census by size, total, gaps 0/1/2 and branched strict gaps')
    print('\n'.join(summaries))
    require('\n'.join(summaries) in Path('proof.md').read_text(),'printed census')

if __name__=='__main__':
    data=json.loads(Path('certificate.json').read_text())
    check_potential(data)
    if '--print' in sys.argv:
        print(render(data))
    else:
        require('\n'+render(data)+'\n' in Path('proof.md').read_text(),'printed tables')
        if '--tables-only' not in sys.argv:
            check_census(data,Path('census.txt'))
