"""Independent RobinX checker for B8K2P30 (auditor-written).

Instance: instance_from_log.xml, the verbatim curl capture of the live
B8K2P30.xml found in ../../../logs/sweep-robinx-b8k2p30.log lines 501-612.
Semantics follow RobinX ClassConstraint.cpp (CA1, CA3 GAMES mode, BR2, SE1),
as quoted in the same log. Generic: reads constraints from the XML.
"""
import sys
import xml.etree.ElementTree as ET
from itertools import combinations


def ids(s):
    return [int(x) for x in s.split(';') if x != ''] if s else []


def load_instance(path):
    r = ET.parse(path).getroot()
    teams = [int(t.get('id')) for t in r.iter('team')]
    slots = [int(s.get('id')) for s in r.iter('slot')]
    fmt = r.find('Structure/Format')
    assert fmt.findtext('numberRoundRobin') == '2'
    assert fmt.findtext('compactness') == 'C'
    assert fmt.findtext('gameMode') in ('NULL', '', None)
    assert r.findtext('ObjectiveFunction/Objective') == 'SC'
    tg = {int(g.get('id')): [int(t.get('id')) for t in r.iter('team')
                             if int(g.get('id')) in ids(t.get('teamGroups'))]
          for g in r.iter('teamGroup')}
    sg = {int(g.get('id')): [int(s.get('id')) for s in r.iter('slot')
                             if int(s.get('slotGroup')) == int(g.get('id'))]
          for g in r.iter('slotGroup')}
    cons = []
    for c in r.find('Constraints').iter():
        if c.tag in ('CA1', 'CA2', 'CA3', 'CA4', 'CA5', 'GA1', 'BR1', 'BR2',
                     'BR3', 'BR4', 'FA2', 'SE1', 'SE2'):
            cons.append((c.tag, dict(c.attrib)))
    known = {'CA1', 'CA3', 'BR2', 'SE1'}
    for tag, _ in cons:
        assert tag in known, 'unsupported constraint ' + tag
    return teams, slots, tg, sg, cons


def coll(a, tkey, gkey, groups):
    out = set(ids(a.get(tkey, '')))
    for g in ids(a.get(gkey, '')):
        out |= set(groups[g])
    return sorted(out)


def load_solution(path):
    r = ET.parse(path).getroot()
    games = [(int(g.get('home')), int(g.get('away')), int(g.get('slot')))
             for g in r.iter('ScheduledMatch')]
    ov = r.find('MetaData/ObjectiveValue')
    return games, ov.attrib if ov is not None else None


def score(inst, games, verbose=True):
    teams, slots, tg, sg, cons = inst
    hard = 0
    soft = 0
    det = {}
    # format: 2RR, each ordered pair exactly once, compact
    pairs = sorted((h, a) for h, a, s in games)
    want = sorted((i, j) for i in teams for j in teams if i != j)
    if pairs != want:
        hard += 1000; det['format_pairs'] = 'FAIL'
    for t in teams:
        ss = sorted(s for h, a, s in games if t in (h, a))
        if ss != slots:
            hard += 1000; det['compact_%d' % t] = 'FAIL'
    for h, a, s in games:
        assert s in slots and h in teams and a in teams and h != a
    venue = {}  # (team, slot) -> 'H'/'A'
    for h, a, s in games:
        venue[h, s] = 'H'; venue[a, s] = 'A'
    when = {(h, a): s for h, a, s in games}
    for tag, a in cons:
        pen = int(a['penalty'])
        p = 0
        if tag == 'CA1':
            T = coll(a, 'teams', 'teamGroups', tg)
            S = coll(a, 'slots', 'slotGroups', sg)
            mode = a['mode']
            for t in T:
                n = sum(1 for h, aw, s in games if s in S and (
                    (mode == 'H' and h == t) or (mode == 'A' and aw == t)
                    or (mode == 'HA' and t in (h, aw))))
                p += max(0, n - int(a['max'])) + max(0, int(a['min']) - n)
        elif tag == 'CA3':
            assert a['mode2'] == 'GAMES'
            T1 = coll(a, 'teams1', 'teamGroups1', tg)
            T2 = set(coll(a, 'teams2', 'teamGroups2', tg))
            k = int(a['intp'])
            for t in T1:
                ms = sorted((s, h, aw) for h, aw, s in games if t in (h, aw))
                for i in range(len(ms) - k + 1):
                    cnt = 0
                    for s, h, aw in ms[i:i + k]:
                        if a['mode1'] in ('H', 'HA') and h == t and aw in T2:
                            cnt += 1
                        if a['mode1'] in ('A', 'HA') and aw == t and h in T2:
                            cnt += 1
                    p += max(0, cnt - int(a['max'])) + max(0, int(a['min']) - cnt)
        elif tag == 'BR2':
            assert a['mode1'] == 'REGULAR'
            T = coll(a, 'teams', 'teamGroups', tg)
            S = set(coll(a, 'slots', 'slotGroups', sg))
            nb = 0
            for t in T:
                seq = [venue[t, s] for s in slots]
                for i in range(1, len(seq)):
                    if seq[i] == seq[i - 1] and slots[i] in S:
                        nb += 1
            k = int(a['intp'])
            p = max(0, nb - k) if a['mode2'] == 'LEQ' else abs(nb - k)
            det['breaks'] = nb
        elif tag == 'SE1':
            T = coll(a, 'teams', 'teamGroups', tg)
            for i, j in combinations(T, 2):
                d = abs(when[i, j] - when[j, i]) - 1
                p += max(0, int(a['min']) - d)
        if a['type'] == 'HARD':
            hard += p * pen
        else:
            soft += p * pen
        det.setdefault(tag + '_' + a['type'], 0)
        det[tag + '_' + a['type']] += p * pen
    if verbose:
        for t in teams:
            print(t, ''.join(venue[t, s] for s in slots))
        print(det)
    return hard, soft


if __name__ == '__main__':
    inst = load_instance(sys.argv[1])
    games, ov = load_solution(sys.argv[2])
    h, s = score(inst, games)
    print('claimed', ov, 'computed (infeasibility, objective) =', (h, s))
