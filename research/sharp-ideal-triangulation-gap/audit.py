"""Extra tests: recompute the edge circuits and the starting stars by a different
method, and check that six damaged inputs are rejected."""
import io
from unittest.mock import patch
import check as c
import witness
from collections import Counter
import json
from bounds import require

# Recompute components from the two oriented walks along each edge, without
# using the verifier's precomputed facets, permutation action or union-find.
def walk(G,first=0,only_first=False):
    seen = set()
    out = []
    for i in range(first,len(G)//4*6):
        if i in seen: continue
        seen.add(i)
        a,b = c.EDGES[i%6]
        starts = [4*(i//6)+f for f in range(4) if f!=a and f!=b]
        group,ends = [i],[]
        for f in starts:
            h,x,y = f,a,b
            while G[h]:
                j,p = G[h]
                x,y = p[x],p[y]
                h = 4*j+(6-x-y-p[h%4])
                t = 6*j+c.EDGES.index(tuple(sorted([x,y])))
                if t==i: break
                require(t not in seen,'walk intersection')
                group.append(t)
                seen.add(t)
            else:
                ends.append(h)
                continue
            break
        out.append((sorted(group),sorted(ends)))
        if only_first: break
    return out

def stars(G):
    (s,b), = walk(G,only_first=True)
    if len(s)>5: return
    if not b:
        if len(s)==5: yield c.normal(G,s)
        return
    for H in c.attach(G,b[-1]):
        yield from stars(H)

def check_steps():
    real = c.parts
    counts = Counter()
    def both(G):
        first = real(G)
        require([(a,sorted(b)) for a,b in first]==walk(G),'component check')
        counts['walks'] += 1
        return first
    with patch.object(c,'parts',both), open('tree.txt') as f:
        proof = c.verify(f)
    other = list(stars([None]*4))
    require(counts=={"walks":108371},"component counts")
    print(counts,len(other),len(set(other)),flush=True)
    require(set(other)==proof.stars and len(other)==141,'five-stars')

def reject(call,why):
    try:
        call()
    except (ValueError, StopIteration) as exc:
        print('rejected',why,str(exc)[:75])
        return
    raise AssertionError('accepted '+why)

def mutations():
    with open('tree.txt') as f: rows = f.readlines()
    def run(r):
        c.verify(io.StringIO(''.join(r)))
    reject(lambda:run(['[0,0]\n']+rows[1:]),'zero multiplier')
    reject(lambda:run(rows[:-1]),'missing last record')
    reject(lambda:run(rows+rows[-1:]),'additional record')
    j = next(i for i,r in enumerate(rows) if r[0].isdigit())
    reject(lambda:run(rows[:j]+['999\n']+rows[j+1:]),'nonexistent face')
    starts = list(c.local.stars())
    # Omit a late duplicate, so the bound stream alone does not detect it.
    with patch.object(c.local,'stars',lambda:iter(starts[:100]+starts[101:])):
        reject(lambda:run(rows),'missing initial star')
    with open('example.json') as f: ex = json.load(f)
    T = c.top.decode(ex['signature'])
    ex['angles'] = [33333333333333]*30
    reject(lambda:witness.volume(witness.system(10,witness.topology(T)),ex['angles']),'bad seed')

if __name__=='__main__':
    check_steps()
    mutations()
