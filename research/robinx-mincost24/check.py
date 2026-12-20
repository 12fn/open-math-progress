#!/usr/bin/env python3
"""Standalone checker. Only Python standard library. No search modules."""
import hashlib
import sys
from itertools import combinations, product
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent
INSTANCE = ROOT/'sources/MinCost24.xml'
PUBLIC = ROOT/'sources/incumbent.xml'
TEAMS, ROUNDS = range(24), range(23)
PAIRS = set(combinations(TEAMS, 2))

def require(test, error):
    if not test:
        raise ValueError(error)

def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, 'wrong input bytes')
    return ET.fromstring(raw)

def costs():
    doc = pinned(INSTANCE, 'b9b3f5f32fb46b1e518af69ef9ab36affd49e9d3e2cb310723ce2ec2761e2c4c')
    require(doc.findtext('MetaData/InstanceName')=='MinCost24', 'instance')
    f = doc.find('Structure/Format')
    require(f.findtext('numberRoundRobin')=='1' and f.findtext('compactness')=='C'
            and f.get('leagueIds')=='0' and not len(doc.find('Structure/AdditionalGames')), 'format')
    require(doc.findtext('ObjectiveFunction/Objective')=='CR', 'objective')
    require(all(len(group)==0 for group in doc.find('Constraints')), 'extra constraints')
    require(sorted((int(t.get('id')),t.get('league')) for t in doc.findall('Resources/Teams/team'))
            == [(t,'0') for t in TEAMS], 'teams')
    require(sorted(int(t.get('id')) for t in doc.findall('Resources/Slots/slot'))
            == list(range(46)), 'slot resources')
    table = {}
    for c in doc.find('Data/Costs'):
        k = tuple(int(c.get(a)) for a in ('team1','team2','slot'))
        require(c.tag=='cost' and k not in table, 'duplicate or invalid price')
        table[k] = int(c.get('cost'))
    require(table.keys()==set(product(TEAMS,TEAMS,ROUNDS)), 'priced domain')
    return table

def score(doc, table):
    require(doc.tag=='Solution' and [c.tag for c in doc]==['MetaData','Games'], 'solution structure')
    meta, games = doc
    require(len(meta.findall('InstanceName'))==1 and meta.findtext('InstanceName')=='MinCost24', 'name')
    require(len(meta.findall('ObjectiveValue'))==1, 'objective metadata')
    obj = meta.find('ObjectiveValue')
    require(obj.get('infeasibility')=='0', 'infeasibility')
    require(list(doc.iter('ScheduledMatch')) == list(games), 'game placement')
    seen = set()
    attendance = []
    total = 0
    for g in games:
        require(g.tag=='ScheduledMatch' and set(g.keys())=={'home','away','slot'} and not len(g), 'game')
        h,a,r = (int(g.get(k)) for k in ('home','away','slot'))
        require(h in TEAMS and a in TEAMS and r in ROUNDS and h!=a, 'illegal fixture')
        key = tuple(sorted([h,a]))
        require(key not in seen, 'repeated pair')
        seen.add(key)
        attendance.extend([(r,h),(r,a)])
        total += table[h,a,r]
    require(seen==PAIRS, 'missing pair')
    require(sorted(attendance)==list(product(ROUNDS,TEAMS)), 'team-round multiplicity')
    require(obj.get('objective')==str(total), 'incorrect score')
    return total

def baseline(table):
    doc = pinned(PUBLIC, '75e821eb94c03a0cbdb608dbe9bf45de0d326b8bd445cdd71460ac06c0c64cc3')
    v = score(doc, table)
    require(v==12494, 'baseline mismatch')
    return v

def check(path):
    table = costs()
    old = baseline(table)
    new = score(ET.parse(path).getroot(),table)
    require(new<old, 'no improvement')
    print(f'OK, all {len(PAIRS)} pairs and {len(TEAMS)*len(ROUNDS)} team-rounds. {old} -> {new}, saving {old-new}')
    return new

if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else ROOT/'certificates/MinCost24.xml')
