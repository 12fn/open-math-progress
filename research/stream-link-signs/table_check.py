"""Verify the symmetry witnesses against a transcription of Nguyen et al., Table 1 and Fig. 5."""
import json
import sys
from pathlib import Path

def check(valid, label):
    if not valid:
        raise ValueError(label)

def verify(table):
    # Rows in paper order, 1-based labels. Outside equal-rate sets from G.3 and G.4.
    shapes = ['31','13','122','221','212','212','112','212','211','212','112','211','112','211']
    paths = ['123','234','45','12','12','45','34','45','12','12','34','12','34','12']
    names = ['G.'+str(i+1) for i in range(6)]+['B.'+str(i+1) for i in range(8)]
    check(set(table)==set(names),'rows')
    for row,shape,path in zip(names,shapes,paths):
        sizes,edges,S,cert = table[row]
        check(sizes==shape and S==path,row)
        levels = [i for i,n in enumerate(shape) for _ in range(int(n))]
        f = {str(i+1):h for i,h in enumerate(levels)}
        possible = {a+b for a in f for b in f if f[b]==f[a]+1}
        if row in ('G.3','G.4'):
            # Figure 5 pairs the two outer leaves with the intermediate
            # patches left-to-left, right-to-right. The hub meets both.
            possible -= {'25','34'} if row=='G.3' else {'14','23'}
        check(sorted(edges)==sorted(possible) and len({f[i] for i in S})==1,row)
        if row.startswith('B'):
            check(cert==('top' if f[S[0]]==0 else 'bottom'),row)
            check(f[S[0]] in {0,2},row)
            def neighbors(i):
                return {e.replace(i,'') for e in edges if i in e}
            check(neighbors(S[0])==neighbors(S[1]) and len(neighbors(S[0]))==1,row)
        else:
            tied = {'G.3':'23','G.4':'34'}.get(row,'')
            check(len(cert)==len(S)-1,row)
            for j,w in enumerate(cert):
                # Adjacent transpositions generate every permutation of the string.
                check(sorted(w)==sorted(f),row)
                perm = dict(zip(f,w))
                check(''.join(perm[i] for i in S)==S[:j]+S[j+1]+S[j]+S[j+2:],row)
                for i in f:
                    check(f[perm[i]]==f[i],row)
                    if i not in S and i!=perm[i]:
                        check(i in tied and perm[i] in tied,row)
                check({perm[i]+perm[h] for i,h in edges}==possible,row)

if __name__=='__main__':
    doc = json.loads(Path(__file__).with_name('table.json').read_text())
    verify(doc)
    for row,i,j,bad in [('G.3',3,0,'12354'),('G.4',1,0,'14'),('B.1',1,2,'14')]:
        data = json.loads(json.dumps(doc))
        data[row][i][j] = bad
        try:
            verify(data)
        except ValueError as exc:
            check(str(exc)==row,'unexpected rejection')
            print('REJECT altered',row)
        else:
            sys.exit('corrupted table accepted')
    print('PASS  Table 1 symmetry witnesses')
