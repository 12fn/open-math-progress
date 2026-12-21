"""Build certificates from a template expansion of the orange table.
Run here with Python 3. No imports from the verifier.
"""
from itertools import permutations, combinations, product
from pathlib import Path
from io import StringIO
import argparse

# 0 X Y A M B in increasing index order. A=2X, M=X+Y, B=2Y.
names = '0XYAMB'
vertices = [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
arrows = list(permutations(range(6), 2))
swap = [0,2,1,5,4,3]


def encode(net):
    return ''.join(names[i] + names[j] for i,j in sorted(net))


def winners():
    # Each tuple gives the Table 1 row arrow, conversion, last arrow.
    answer = {}
    for j,last in enumerate(['B0','BX','BA','M0','MX','MY']):
        for row,turn in [('X0','MB'), ('A0','MB'), ('X0','AB')]:
            if row+turn == 'X0MB' and j>=2: continue
            if row+turn == 'A0MB' and j>=3: continue
            if turn == 'AB' and last == 'BA': continue
            family = ('3' if turn=='AB' else '2') + row[0] + last
            options = {'A0':['A0','AX'], 'B0':['B0','BY'], 'AB':['AB','AM'], 'BA':['BA','BM']}
            for rs in product(*(options.get(t,[t]) for t in [row,'YA',turn,last])):
                for p in [list(range(6)),swap]:
                    n = [(p[names.index(s)],p[names.index(t)]) for s,t in rs]
                    assert encode(n) not in answer
                    answer[encode(n)]=family
    return answer


def rank(net):
    (s,t),*rest=net
    a,b=vertices[s]
    u,v=vertices[t]
    for i,j in rest:
        x,y=vertices[i]
        z,w=vertices[j]
        if (u-a)*(w-y)!=(v-b)*(z-x): return 2
    return 1


def shape(net):
    # Select a collinear triple, parallelogram, or remaining case.
    src={i for i,_ in net}
    if len(src)<4: return 'R'
    if any(set(t)<=src for t in [(0,1,3),(0,2,5),(3,4,5)]): return 'L'
    if {1,2,4}<=src: return 'P'
    return 'C'


def cases(table, out):
    for net in combinations(arrows,4):
        k=encode(net)
        print(k,rank(net),shape(net),table.get(k,'-'),file=out)


def rates(table, out):
    # All rates four times those used in the construction in proof.md.
    # Order: row, YA, conversion, last.
    for key in sorted(set(table.values())):
        group,row,s,t=key
        dx,dy=[i-j for i,j in zip(vertices[names.index(t)],vertices[names.index(s)])]
        total_loss, weight_loss = -dx-dy, -dx-2*dy
        if row == 'A':
            y_rate = 4*(1+total_loss)
            gain = 4*(1+weight_loss)
        else:
            y_rate = 2+4*total_loss
            gain = 2+4*weight_loss
        turn = 'MB' if group == '2' else 'AB'
        turn_rate = gain if turn == 'MB' else gain//2
        print(key, row+'0YA'+turn+s+t, 2, y_rate, turn_rate, 4, file=out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--compare', action='store_true', help='regenerate in memory and compare')
    args = parser.parse_args()
    table = winners()
    for name, emit in [('cases.txt', cases), ('rates.txt', rates)]:
        buf = StringIO()
        emit(table, buf)
        data = buf.getvalue().encode('ascii')
        if args.compare:
            if Path(name).read_bytes() != data:
                raise SystemExit('regeneration mismatch: '+name)
            print(name, 'regenerates exactly')
        else:
            Path(name).write_bytes(data)
