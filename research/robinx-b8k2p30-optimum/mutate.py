"""Run known good inputs, then corrupt each kind of certificate in memory."""
import io
from pathlib import Path
import xml.etree.ElementTree as ET
import check

def reject(test, function, *args):
    try:
        function(*args)
    except ValueError as err:
        print(f'Rejected {test} ({err})')
        return
    raise RuntimeError(f'Accepted {test}')

check.upper(check.SOLUTION)
check.lower(check.FOREST,check.BOUND)
data = Path(check.SOLUTION).read_text()
reject('false objective',check.upper,io.StringIO(data.replace('objective="10"', 'objective="9"')))
games = ET.fromstring(data)
games.find('Games')[0].set('slot','1')
reject('moved match',check.upper,io.BytesIO(ET.tostring(games)))
games = ET.fromstring(data)
for m in games.find('Games'):
    if {m.get('home'),m.get('away')} == {'0','7'}:
        m.set('home',str(7-int(m.get('home'))))
        m.set('away',str(7-int(m.get('away'))))
reject('swapped venues violating CA1',check.upper,io.BytesIO(ET.tostring(games)))
games = ET.fromstring(data)
for m in games.find('Games'):
    if m.get('slot') in ('0','8'):
        m.set('slot',str(8-int(m.get('slot'))))
reject('swapped unrestricted rounds',check.upper,io.BytesIO(ET.tostring(games)))
bound = Path(check.BOUND).read_text()
reject('inflated lower bound',check.lower,check.FOREST,
       io.StringIO(bound.replace('>10<','>11<')))
lines = Path(check.FOREST).read_text().splitlines()
def forest(tag, modified):
    reject(tag,check.lower,io.StringIO('\n'.join(modified)),check.BOUND)
forest('omitted matrix',lines[1:])
forest('duplicated matrix',lines+[lines[-1]])
k = max(range(len(lines)),key=lambda x: len(lines[x]))
bad = lines.copy()
bad[k] = bad[k][:-1]
forest('missing last child',bad)
bad = lines.copy()
prefix,word = bad[k].rsplit(' ',1)
bad[k] = prefix+' '+word[0]+word[0]+word[2:]
forest('pair reused on path',bad)
bad = lines.copy()
bad[0] += 'A'
forest('trailing node',bad)
