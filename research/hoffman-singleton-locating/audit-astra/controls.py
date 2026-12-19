"""A small positive and negative test on the same six-colour batch."""
from batch import build
from graph import N,V
import subprocess, tempfile
from pathlib import Path
rows=Path('cubes/32.txt').read_text().splitlines()
text=build(rows)
with tempfile.TemporaryDirectory(dir='.') as wd:
    cnf=Path(wd)/'test.cnf'
    proof=Path(wd)/'empty.drat'
    proof.write_bytes(b'')
    cnf.write_text(text)
    p=subprocess.run(['./drat-trim',cnf,proof,'-i','-U'],capture_output=True,text=True)
    assert p.returncode!=0 and 's VERIFIED' not in p.stdout
    print('Rejected the empty proof for job 32, status',p.returncode)
    print(p.stdout.strip())
    # Drop the 1050*6 signature obligations and nothing else.
    body=text.splitlines()[1:]
    # Some other clauses also have width 8, so identify the obligations by
    # their two negative X literals, followed by six positive XOR indicators.
    def demand(line):
        vals=list(map(int,line.split()))
        return len(vals)==9 and -300<=vals[0]<0 and -300<=vals[1]<0 and min(vals[2:8])>=601
    relaxed=[line for line in body if not demand(line)]
    assert len(body)-len(relaxed)==6300
    cnf.write_text(f'p cnf {6950+len(rows)} {len(relaxed)}\n'+'\n'.join(relaxed)+'\n')
    p=subprocess.run(['./cadical','-q',cnf],capture_output=True,text=True)
    assert p.returncode==10
    trues={int(w) for line in p.stdout.splitlines() if line.startswith('v ') for w in line.split()[1:] if int(w)>0}
    f=[next(i for i in range(6) if 6*v+1+i in trues) for v in V]
    assert len(set(f))==6 and all(f[u]!=f[v] for v in V for u in N[v])
    assert any(all(int(row.split()[i])==sum(1<<v for v in V if f[v]==i) for i in range(4)) for row in rows)
    words=[(f[v],frozenset(f[u] for u in N[v])) for v in V]
    assert len(set(words))<50
    print('Dropping signature obligations admits proper six-colouring', ''.join(map(str,f)), 'with',len(set(words)), 'distinct signatures')
