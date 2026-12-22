"""Crosscap numbers of the alternating 13-crossing knots, from state surfaces.

For an alternating diagram some nonorientable state surface realizes the
crosscap number (Adams and Kindred). states.cpp tries every state.
"""
import json,subprocess
from pathlib import Path
from database_knotinfo import link_list
ROOT=Path(__file__).resolve().parent
def values():
    rows=[r for r in link_list()[1:] if r['name'].startswith('13a_')]
    text=[]
    for r in rows:
        p=json.loads(r['pd_notation'])
        # Every underpass label is odd and every overpass is entered at an even label.
        if (len(p)!=13 or any(len(x)!=4 for x in p) or
            sorted(x for a,b,c,d in p for x in (b,d))!=list(range(1,27)) or
            sorted(a for a,b,c,d in p)!=list(range(1,27,2)) or
            sorted(min((b,d),key=lambda i:i%2) for a,b,c,d in p)!=list(range(2,27,2))):
            raise ValueError(p)
        text.append(' '.join(map(str,sum(p,[]))))
    out=subprocess.check_output([ROOT/'states'],input='\n'.join(text),text=True).split()
    return {r['name']:int(b) for r,b in zip(rows,out,strict=True)}
if __name__=='__main__':
    for name,b in values().items():print(name,b)
