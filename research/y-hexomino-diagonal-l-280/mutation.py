"""Change the evidence itself. A failed process alone is not a pass."""
from pathlib import Path
from verify import verify
from verify_all import lines, coverage, parse, run

def reject(what,check,expected):
    try:
        check()
    except ValueError as exc:
        if expected not in str(exc): raise
        print('rejected',what)
    else:
        raise RuntimeError('accepted mutation: '+what)

board=Path('panel.txt').read_text().splitlines()
verify('\n'.join(board))
copy=board.copy()
copy[2]=copy[1]
reject('duplicate tile',lambda:verify('\n'.join(copy)),'overlap')
copy[1]='0 0 1 0 2 0 2 1 3 0 4 0'
reject('wrong bump',lambda:verify('\n'.join(copy)),'bad Y')
reject('ambiguous integer',lambda:parse('D 2_4 25 1 24 123 NO'),'noncanonical integer')
rows=list(lines(Path('cert')))
plans=coverage(rows)
reject('missing board',lambda:coverage(rows[1:]),'unaccounted')
reject('duplicate board',lambda:coverage(rows+rows[:1]),'repeated')
for kind in ('D','M','R','tip'):
    a=next(a for t,a in plans if t==kind)
    run(a)
    changed=a.copy()
    changed[-2]=str(int(changed[-2])+1)
    reject('corrupt '+kind+' count',lambda:run(parse(' '.join(changed))),'wrong transcript')
# Deliberately submit a false negative on the known tileable L.
reject('false NO on 280',lambda:run(parse('R 24 47 30 9 0 NO')),"'YES'")
print('PASS: all mutations rejected')
