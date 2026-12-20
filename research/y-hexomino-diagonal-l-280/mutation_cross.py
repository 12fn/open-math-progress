"""Check the second solver's transcript and target validation."""
from crosscheck import all_records, audit, execute

records=all_records()
audit(records)
try:
    audit(records[1:])
except ValueError as e:
    print('rejected missing second-pass record')
else:
    raise RuntimeError('unexpected coverage')
for t in ('T','C','Z','B'):
    a=next(row.copy() for row in records if row[0]==t)
    a[-2]=str(int(a[-2])+1)
    try:
        execute(a)
    except ValueError as e:
        if 'transcript mismatch' not in str(e):raise
        print('rejected altered second-pass count',t,flush=True)
    else:
        raise RuntimeError('accepted alteration '+t)
print('PASS: second computation mutations')
