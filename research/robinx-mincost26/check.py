#!/usr/bin/env python3
"""Audit the raw RobinX data, both solution XML files and the integer dual.
No search imports, third-party libraries, numerical optimization or floating point.
"""
from hashlib import sha256
from itertools import product, combinations
from pathlib import Path
from xml.etree import ElementTree as ET
import argparse

D = Path(__file__).resolve().parent
T = range(26)
R = range(25)
PIN = '106e90b9003e8b872da6fc240e806d439c5a58117546dc8720441fb48d4f3e00'

def require(ok, why):
    if not ok:
        raise ValueError(why)

def read_instance():
    raw = (D/'data/MinCost26.xml').read_bytes()
    require(sha256(raw).hexdigest() == PIN, 'wrong instance bytes')
    z = ET.fromstring(raw)
    require(z.tag == 'Instance' and z.findtext('MetaData/InstanceName') == 'MinCost26', 'name')
    fmt, = z.findall('Structure/Format')
    require(fmt.get('leagueIds') == '0' and fmt.findtext('numberRoundRobin') == '1'
            and fmt.findtext('compactness') == 'C' and not len(z.find('Structure/AdditionalGames')), 'format')
    require(z.findtext('ObjectiveFunction/Objective') == 'CR'
            and all(len(section)==0 for section in z.find('Constraints')), 'objective/constraints')
    require(sorted((int(n.attrib['id']),n.get('league')) for n in z.findall('Resources/Teams/team'))
            == [(i,'0') for i in T], 'teams')
    require(sorted(int(n.attrib['id']) for n in z.findall('Resources/Slots/slot')) == list(range(50)), 'slots')
    cost = {}
    for node in z.find('Data/Costs'):
        require(node.tag == 'cost', 'cost element')
        a = node.attrib
        key = (int(a['slot']),int(a['team1']),int(a['team2']))
        require(key not in cost, 'duplicate price')
        cost[key] = int(a['cost'])
    require(cost.keys() == set(product(R,T,T)) and min(cost.values()) >= 0, 'cost domain')
    return cost

def audit_schedule(path, cost):
    z = ET.parse(path).getroot()
    require(z.tag=='Solution' and [e.tag for e in z]==['MetaData','Games'], 'solution structure')
    meta = z[0]
    require(meta.findtext('InstanceName')=='MinCost26', 'solution name')
    obj, = meta.findall('ObjectiveValue')
    require(obj.get('infeasibility')=='0', 'infeasibility metadata')
    missing = set(combinations(T,2))
    rounds = [set(T) for _ in R]
    sums = [0 for _ in R]
    for game in z[1]:
        require(game.tag=='ScheduledMatch' and set(game.attrib)=={'home','away','slot'}
                and len(game)==0, 'bad game')
        h = int(game.attrib['home'])
        a = int(game.attrib['away'])
        r = int(game.attrib['slot'])
        require(r in R, 'unpriced slot')
        pair = min(h,a),max(h,a)
        require(pair in missing, 'bad or repeated pair')
        missing.remove(pair)
        require(h in rounds[r] and a in rounds[r], 'team repeated in a round')
        rounds[r].difference_update(pair)
        require(cost[r,h,a] <= cost[r,a,h], 'avoidable orientation cost')
        sums[r] += cost[r,h,a]
    require(not missing and not any(rounds), 'incomplete')
    require(int(obj.attrib['objective'])==sum(sums), 'incorrect objective')
    return sums

def audit_dual(path, cost):
    # Rows 0..324 correspond to unordered pairs, followed by (round,team).
    fields = iter([list(map(int,row.split())) for row in Path(path).read_text().splitlines()])
    scale, advertised = next(fields)
    require(scale>0,'scale')
    price = next(fields)
    require(len(price)==325, 'pair prices')
    for r in R:
        p = next(fields)
        require(len(p)==26,'team prices')
        price.extend(p)
    value = sum(price)
    odd = []
    for weight,*ids in fields:
        S = set(ids)
        require(weight>0 and len(ids)==len(S) and len(S)%2==1 and S<=set(range(975)), 'bad odd set')
        value -= weight*(len(S)//2)
        odd.append((weight,S))
    for e,(i,j) in enumerate(combinations(T,2)):
        for r in R:
            rows = {e,325+26*r+i,325+26*r+j}
            lhs = sum(price[t] for t in rows)
            lhs -= sum(w for w,S in odd if len(S & rows)>=2)
            require(lhs<=scale*cost[r,i,j] and lhs<=scale*cost[r,j,i], f'bad inequality {i} {j} {r}')
    require(value==advertised, 'dual sum')
    return value,scale,-(-value//scale)

def run(solution, dual):
    c = read_instance()
    base = sum(audit_schedule(D/'data/MinCost26_SolALNS.xml',c))
    require(base==15521,'reference score')
    parts = audit_schedule(solution,c)
    total = sum(parts)
    require(total==11712 and base-total==3809, 'unexpected improvement')
    require(parts == [468,388,401,526,403,362,574,304,279,564,447,436,389,
                      293,547,367,406,281,247,518,697,493,741,898,683], 'round sums')
    v,d,lb = audit_dual(dual,c)
    require((v,d,lb)==(1057037904,100000,10571), 'auxiliary bound')
    print('reference',base,'new',total,'saved',base-total)
    print('round costs',*parts)
    print('dual',v,'/',d,'auxiliary interval',lb,total)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--solution',default=D/'cert/schedule.xml')
    parser.add_argument('--dual',default=D/'cert/lower.txt')
    args=parser.parse_args()
    run(args.solution,args.dual)
