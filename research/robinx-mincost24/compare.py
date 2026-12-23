"""Independent data check and second score using the Uthus file."""
import re
import sys
import zipfile
from collections import Counter
from pathlib import Path
from xml.dom.minidom import parse

ROOT = Path(__file__).resolve().parent

def original():
    path = ROOT/'sources/srrmvp.zip'
    if not path.exists():
        sys.exit('sources/srrmvp.zip is missing. README.md says how to download it.')
    with zipfile.ZipFile(path) as archive:
        raw = archive.read('cost24').decode('ascii')
    rows = {}
    for line in raw.splitlines():
        match = re.search(r'cost\[(\d+),(\d+),(\d+)\]\s*=\s*(\d+);',line)
        if not match:
            raise ValueError('unreadable original')
        i,j,k,c = map(int,match.groups())
        if k>23:
            continue
        if (i,j,k) in rows:
            raise ValueError('duplicate original')
        rows[i,j,k]=c
    return rows

def prices():
    rows=original()
    doc=parse(str(ROOT/'sources/MinCost24.xml'))
    matches=Counter((int(x.getAttribute('team1')), int(x.getAttribute('team2')),
                     int(x.getAttribute('slot'))+1, int(x.getAttribute('cost')))
                    for x in doc.getElementsByTagName('cost'))
    if matches!=Counter((i,j,k,rows[i,j,k]) for i in range(24) for j in range(24)
                        for k in range(1,24)) or len(rows)!=13248:
        raise ValueError('table mismatch')
    return rows

def evaluate(path,rows):
    # Maintain two bitsets for each team, recording opponents and dates.
    doc = parse(str(path))
    played = [1<<i for i in range(24)]
    days = [0]*24
    values = [0]*23
    games = doc.getElementsByTagName('ScheduledMatch')
    if len(games)!=276:
        raise ValueError('wrong number of games')
    for g in games:
        h,a,r = (int(g.getAttribute(f)) for f in ['home','away','slot'])
        if not (0 <= h < 24 and 0 <= a < 24 and 0 <= r < 23):
            raise ValueError('out of domain')
        played[h] |= 1<<a
        played[a] |= 1<<h
        days[h] |= 1<<r
        days[a] |= 1<<r
        values[r] += rows[h,a,r+1]
    if min(played)!=(1<<24)-1 or min(days)!=(1<<23)-1:
        raise ValueError('missing opponent or date')
    cost=sum(values)
    if doc.getElementsByTagName('ObjectiveValue')[0].getAttribute('objective')!=str(cost):
        raise ValueError('incorrect score')
    return cost,values

def compare(path):
    rows=prices()
    old,_=evaluate(ROOT/'sources/incumbent.xml',rows)
    new,values=evaluate(path,rows)
    if old!=12494 or new>=old:
        raise ValueError('comparison failed')
    print('All 13248 prices match the Uthus prefix. Slot totals',*values)
    print('Uthus recomputation',old,new,old-new)
    return new

if __name__=='__main__':
    compare(sys.argv[1] if len(sys.argv)>1 else ROOT/'certificates/MinCost24.xml')
