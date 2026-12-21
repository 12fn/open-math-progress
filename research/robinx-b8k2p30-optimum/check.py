"""Standalone certificate verifier for the soft RobinX B8K2P30, Python stdlib.
No search code, downloaded inputs, or optimization packages are used.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import xml.etree.ElementTree as ET

# Each index is a slot. Entries are the team IDs forbidden to play H or A.
NO_H = ('','57','3','6','35','0267','1','24','','4','36','047','5','')
NO_A = ('','','','34','67','','3','0','','3','','','6','14')
TEAMS, SLOTS = range(8), range(14)
PAIRS = list(combinations(TEAMS, 2))
LABEL = 'ABCDEFGHIJKLMNOPQRSTUVWXYZab'
SOLUTION = 'certs/B8K2P30_Sol10.xml'
BOUND = 'certs/B8K2P30_Bound.xml'
FOREST = 'certs/lower.txt'

def require(ok, why):
    if not ok:
        raise ValueError(why)

def places(i, home):
    return all(str(i) not in (NO_H if s in home else NO_A)[s] for s in SLOTS)

def costs(home):
    word = ''.join('H' if s in home else 'A' for s in SLOTS)
    return tuple(sum(len(set(word[s:s+k])) == 1 for s in range(15-k)) for k in (2,3))

def children(element, names):
    require([x.tag for x in element] == names, 'missing or unexpected XML elements')

def upper(path, target=10):
    root = ET.parse(path).getroot()
    require(root.tag == 'Solution', 'expected Solution')
    children(root, ['MetaData','Games'])
    meta, games = root
    children(meta, ['SolutionName','InstanceName','Contributor','Date','SolutionMethod',
                    'ObjectiveValue','Remarks'])
    require(meta.findtext('InstanceName') == 'B8K2P30', 'wrong instance')
    require(meta.find('ObjectiveValue').attrib ==
            dict(infeasibility='0',objective=str(target)), 'wrong cost label')
    children(games, ['ScheduledMatch'] * 56)
    fixture = {}
    played = Counter()
    for g in games:
        require(not len(g) and set(g.attrib) == {'home','away','slot'}, 'bad game')
        h,a,s = (int(g.get(x)) for x in ('home','away','slot'))
        require(s in SLOTS, 'bad date')
        fixture[h,a] = s
        played[h,s] += 1
        played[a,s] += 1
    require(set(fixture) == set(permutations(TEAMS,2)), 'wrong directed games')
    require(all(played[i,s] == 1 for i in TEAMS for s in SLOTS), 'team-slot collision')
    b = w = 0
    for i in TEAMS:
        home = {s for (h,a),s in fixture.items() if h == i}
        require(places(i,home), 'CA1')
        bi,wi = costs(home)
        print(i, "".join("H" if s in home else "A" for s in SLOTS), "breaks",bi,"windows",wi)
        b += bi
        w += wi
    gap = sum(max(0, 3 - (abs(fixture[i,j]-fixture[j,i])-1)) for i,j in PAIRS)
    value = max(b-6,0)+w+gap
    require(value == target, 'wrong computed objective')
    if target == 10:
        require((b,w,gap) == (16,0,0), 'wrong claimed breakdown')
    print(f'feasible, breaks {b}, CA3 {w}, SE1 {gap}, objective {value}')

def row_lists():
    # Decimal digits represent slot totals. There is no carry.
    rows = [[] for i in TEAMS]
    for seven in combinations(SLOTS,7):
        price = sum(costs(seven))
        code = sum(2**s for s in seven)
        digits = sum(10**s for s in seven)
        for i in TEAMS:
            if places(i,seven) and ((5 in seven) == (str(i) not in NO_H[5])):
                rows[i].append((price,code,digits))
    return [sorted(r) for r in rows]

def matrices():
    rows = row_lists()
    minima = [r[0][0] for r in rows]
    spare = 15 - sum(minima)
    def half(ids, extra=spare, total=0, chosen=()):
        if not ids:
            yield extra,total,chosen
            return
        i = ids[0]
        for price,code,digits in rows[i]:
            rest = extra - (price - minima[i])
            if rest < 0:
                break
            if code not in chosen:
                yield from half(ids[1:],rest,total+digits,chosen+(code,))
    table = defaultdict(list)
    for e,t,a in half([3,4,5,6]):
        table[t].append((spare-e,a))
    for e,t,(r0,r1,r2,r7) in half([0,1,2,7]):
        for used,a in table.get(44444444444444-t,()):
            if used <= e:
                key = (r0,r1,r2,*a,r7)
                if len(set(key)) == 8:
                    yield key,e-used

def verify_tree(key, allowance, tree):
    # Read one preorder traversal. A node names a pair. Verify a proof
    # for each possible placement, even ones that may later dead-end.
    homes = [{s for s in SLOTS if r & (1<<s)} for r in key]
    stream = iter(tree)
    def visit(unused, free, balance):
        lab = next(stream, None)
        require(lab is not None and lab in unused, 'missing or repeated split')
        i,j = PAIRS[LABEL.index(lab)]
        common = free[i] & free[j]
        choices = []
        for s in common & (homes[i] - homes[j]):
            for t in common & (homes[j] - homes[i]):
                debit = max(0,4-abs(t-s))
                if debit <= balance:
                    choices.append((debit,s,t))
        for debit,s,t in sorted(choices):
            reduced = free.copy()
            reduced[i] = free[i] - {s,t}
            reduced[j] = free[j] - {s,t}
            visit(unused - {lab}, reduced, balance-debit)
    visit(set(LABEL), [set(SLOTS) for i in TEAMS], allowance)
    require(next(stream,None) is None, 'extra nodes')

def lower(path, bound):
    root = ET.parse(bound).getroot()
    require(root.tag == 'Bound', 'expected Bound')
    children(root, ['MetaData','LowerBound'])
    meta,lb = root
    children(meta, ['InstanceName','BoundName','Contributor','Date','Remarks'])
    children(lb, ['Infeasibility','Objective'])
    require(meta.findtext('InstanceName') ==
            './Repository/SoftConstraintOptimization/Instances/B8K2P30.xml', 'wrong instance')
    require(lb[0].text == '0' and lb[1].text == '10', 'wrong lower bound')
    cert = {}
    with (path if hasattr(path,"read") else open(path)) as f:
        for line in f:
            fields = line.split()
            require(len(fields) == 9, 'wrong arity')
            k = tuple(map(int, fields[:8]))
            require(k not in cert, 'duplicate matrix')
            cert[k] = fields[-1]
    counts, nodes = Counter(),Counter()
    for key,allowance in matrices():
        require(key in cert, 'uncovered matrix')
        tree = cert.pop(key)
        verify_tree(key,allowance,tree)
        counts[allowance] += 1
        nodes[allowance] += len(tree)
    require(not cert, 'spurious matrix')
    print('SE1 budget | matrices | nodes')
    for k in sorted(counts):
        print(f'{k:10} {counts[k]:10} {nodes[k]:7}')
    print(f'lower bound 10 verified, {sum(counts.values())} matrices, {sum(nodes.values())} nodes')

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--solution',default=SOLUTION)
    p.add_argument('--forest',default=FOREST)
    p.add_argument('--bound',default=BOUND)
    args = p.parse_args()
    try:
        upper(args.solution)
        lower(args.forest,args.bound)
    except (ValueError,ET.ParseError,OSError) as err:
        raise SystemExit(f'REJECT: {err}')
