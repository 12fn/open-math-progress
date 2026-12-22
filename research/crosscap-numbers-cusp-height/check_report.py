"""Compare the table printed in proof.md with the results returned by the checkers."""
import re
from check import *
from check_upper import ALL,verify,witness
from database_knotinfo import link_list
rows={r['name']:r for r in link_list()[1:]}
def row(name):
    p=json.loads(rows[name]['pd_notation'])
    tag,*rest=verify(name,p,witness(name))
    label='S '+str(rest[0]) if tag=='state' else 'N '+','.join(map(str,rest))
    lo,hi=check(p,read(name))
    return f"|{name}|{lo}|{hi}|{label}|"
expected=[row(name) for name in ALL]
def test(text):
    need([s for s in text.splitlines() if re.match(r'\|1[12]n_\d+\|\d+\|',s)]==expected,'proof table')
s=(ROOT/'proof.md').read_text()
test(s)
try:test(s.replace('8956836','8956837'))
except ValueError:print('proof table matches, altered table rejected')
else:raise RuntimeError('altered table accepted')
