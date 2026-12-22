from smoothzero import *
from check import release
R0=release()[0]
for n in ['L11n118{0}','L10n14{0}','L11n39{1}','L11n112{1}','L11n113{0}']:
 L=R.Link.fromPD([[x+1 for x in r] for r in json.loads(R0[n]['PD Notation'].replace(';',','))])
 print(n,L.brief(),smooth(L,1),flush=True)
