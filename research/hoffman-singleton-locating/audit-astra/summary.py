"""Check cover accounting and produce the human-readable log and batch index."""
from pathlib import Path
from collections import Counter
import json, re
assert __debug__
lines=Path('split.log').read_text().splitlines()
census={int(f[1]):list(map(int,f[2:7])) for f in map(str.split,lines) if f[0]=='done'}
totals=list(map(int,lines[-1].split()[1:]))
assert set(census)==set(range(34)) and lines[-1].startswith('TOTAL ')
assert totals==list(map(sum,zip(*census.values())))
timers=Counter()
batches=Counter()
warning=0
logs={}
for part in 'ABCD':
    events=Path(f'cert{part}.log').read_text().splitlines()
    assert events[-1].startswith('done ')
    for e in events[1:-1]:
        k,num,s,c=e.split()
        assert k not in logs
        logs[k]=(int(num),float(s),float(c))
with open('batches.tsv','w') as tsv,open('checker.log','w') as log:
    print('tag','job','begin','end','solve_s','check_s','cnf_sha256','drat_sha256',sep='\t',file=tsv)
    for job in range(34):
        with open(f'cubes/{job}.txt') as inp:
            assert sum(1 for _ in inp)==census[job][-1]
        for begin in range(0,census[job][-1],1024):
            end=min(begin+1024,census[job][-1])
            tag=f'{job:02d}-{begin:07d}'
            prefix='proofs/'+tag
            rec=json.loads(Path(prefix+'.json').read_text())
            assert (rec['job'],rec['begin'],rec['end'])==(job,begin,end)
            assert Path(prefix+'.drat.xz').stat().st_size>0
            solver,checker=rec['solve'],rec['check']
            assert solver['command']==['./cadical','--plain','--no-lucky','--no-walk','-q',prefix+'.cnf',prefix+'.drat']
            assert checker['command']==['./drat-trim',prefix+'.cnf',prefix+'.drat','-i','-U']
            assert solver['exit']==20 and solver['stdout'].strip()=='s UNSATISFIABLE'
            assert checker['exit']==0 and 's VERIFIED' in checker['stdout'].splitlines()
            assert logs.pop(tag)==(end-begin,solver['seconds'],checker['seconds'])
            assert not solver['stderr'] and not checker['stderr']
            warning+=int('warning' in checker['stdout'].lower())
            print(tag,job,begin,end,solver['seconds'],checker['seconds'],rec['cnf'],rec['drat'],sep='\t',file=tsv)
            for stage,record in [('solve',solver),('check',checker)]:
                print('$',' '.join(record['command']),file=log)
                print(record['stdout'],end='',file=log)
                print(f"exit {record['exit']}, {record['seconds']:.6f} s",file=log)
                timers[stage]+=record['seconds']
            batches[job]+=1
assert not logs
print('pairs triples passing_triples quadruples cubes')
print(*totals)
print('job cases batches')
for j in range(34):print(j,census[j][-1],batches[j])
print(sum(batches.values()),'UNSAT and VERIFIED batches covering',totals[-1],'cases')
print('Warnings in checker logs:',warning)
print('Wall seconds summed over invocations:',dict(timers))
