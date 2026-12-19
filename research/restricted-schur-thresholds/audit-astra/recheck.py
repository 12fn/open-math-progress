"""Infer sufficient hypotheses from proof trees backwards and compare exact output."""
import json, csv
from pathlib import Path
from collections import Counter
from boundaries import N, threshold
from exact import validate, setup

here = Path(__file__).resolve().parent

def check_root(l,k,n):
    filename = here.parent/'cert'/f'{l}-{k}.json'
    counts = Counter()
    def merge(a,b):
        assert all(a[x]==b[x] for x in a.keys() & b.keys())
        return {**a,**b}
    def need(node,depth):
        """Any colouring extending the returned partial word has a hit."""
        counts['depth'] = max(counts['depth'],depth)
        kind,*rest = node
        assert type(kind) is int
        if kind==2:
            counts['split'] += 1
            pos,left,right = rest
            assert type(pos) is int and 1<=pos<=n
            a,b = need(left,depth+1),need(right,depth+1)
            assert a.pop(pos,0)==0 and b.pop(pos,1)==1
            return merge(a,b)
        assert kind in (0,1)
        assert len(rest) in (k,k+1)
        vals = rest[:k]
        assert all(type(x) is int and x>0 for x in vals)
        goal = sum(vals)
        assert goal<=n and len(set(vals+[goal]))==l+1
        a = dict.fromkeys(vals,kind)
        if len(rest)==k:
            counts['leaf'] += 1
            a[goal] = kind
            return a
        counts['force'] += 1
        b = need(rest[k],depth+1)
        # At this target the same colour as all summands gives a hit here.
        # The other colour suffices to use the child's statement.
        assert b.pop(goal,1-kind)==1-kind
        return merge(a,b)
    root = need(json.loads(filename.read_text()),1)
    assert root=={1:0}
    assert counts['split']+1==counts['leaf']
    return counts

def main():
    if not __debug__: raise RuntimeError('Use normal Python, assertions required')
    pairs = {(l,k) for l in range(3,10) for k in range(l,max(10,l+3))}
    modes = ('exact','relaxed','literal')
    data = {}
    for r in csv.DictReader((here/'grid.csv').read_text().splitlines()):
        l,k = int(r['ell']),int(r['k'])
        mode = r['mode']
        n = int(r['minimum'])
        word = r['avoider']
        assert set(word)==set('RB') and len(word)==n-1
        validate(word,k,setup(k,l,mode))
        assert (l,k,mode) not in data
        data[l,k,mode] = n
    assert set(data)=={(l,k,mode) for l,k in pairs for mode in modes}
    print("ell k K N exact relaxed literal")
    for l,k in sorted(pairs):
        K = threshold(l)
        n = N(l,k)
        a,b,c = [data[l,k,mode] for mode in modes]
        assert a==b and (a==n if k>=K else a>n)
        assert c==N(l-1,k)<n  # On this grid only
        print(l,k,K,n,a,b,c)
    print('ell k N splits forces leaves max_nodes_on_path')
    total = Counter()
    for l in range(3,7):
        for k in range(l+(l>4),l+4):
            t = check_root(l,k,N(l,k))
            print(l,k,N(l,k),t['split'],t['force'],t['leaf'],t['depth'])
            total.update(t)
    print('Total splits, forces, leaves, nodes:',total['split'],total['force'],
          total['leaf'],total['split']+total['force']+total['leaf'])

if __name__=='__main__':
    main()
