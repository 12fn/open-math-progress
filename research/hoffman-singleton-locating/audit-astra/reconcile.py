"""Join the backward checker index to all three forward runs by batch id."""
import csv, json, re
from pathlib import Path
rows=list(csv.DictReader(open("batches.tsv"),delimiter='\t'))
records={r['tag']:r for r in rows}
assert len(records)==len(rows)
assert {p.stem for p in Path('proofs').glob('*.json')}==set(records)
assert {p.name[:-8] for p in Path('proofs').glob('*.drat.xz')}==set(records)
verified=set()
cases=0
elapsed=0
for i in range(1,4):
    text=Path(f'replay{i}.log').read_text()
    assert text.splitlines()[-1].startswith("VERIFIED ")
    assert 'NOT VERIFIED' not in text
    batches=text.split('batch ')[1:]
    for block in batches:
        tag,n,seconds=block.splitlines()[0].split()
        assert tag not in verified
        rec=records[tag]
        assert int(n)==int(rec['end'])-int(rec['begin'])
        assert block.splitlines().count('s VERIFIED')==1
        verified.add(tag)
        cases+=int(n)
        elapsed+=float(seconds)
    print('pass',i,text.splitlines()[-1])
assert verified==set(records)
assert cases==int(Path('split.log').read_text().splitlines()[-1].split()[-1])
print('EXACT MATCH',len(verified),'batch IDs and',cases,'cases. Forward checker seconds',round(elapsed,3))
