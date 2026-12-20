"""Read bibliographic sources and registries for the priority review."""
from urllib.request import urlopen,Request
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
targets = {}
for name,arx,doi,oa in [('michel','1609.04530','10.1116/1.4967995','W2522860835'),('skirlo','1408.6915','10.1116/1.4913316','W1983478483')]:
 targets[name+'-abs']='https://arxiv.org/abs/'+arx
 targets[name+'-oa']='https://api.openalex.org/works/'+oa
 targets[name+'-fwd']='https://api.openalex.org/works?filter=cites:'+oa
 targets[name+'-s2']='https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citationCount,citations.title,citations.externalIds'
 targets[name+'-oc']='https://api.opencitations.net/index/v2/citations/doi:'+doi
 targets[name+'-cr']='https://api.crossref.org/works/'+doi
targets['next']='https://api.crossref.org/works/10.1007/s12095-018-0281-x'
targets['oeis1']='https://oeis.org/search?q=peak-sidelobe+distance&fmt=json'
targets['oeis2']='https://oeis.org/search?q=alignment+marks&fmt=json'
targets['oeis3']='https://oeis.org/search?q=autocorrelation+binary+matrix&fmt=json'
targets['left']='https://lefttosolve.com/'
targets['isit']='https://isitsolved.com/'
targets['armchair']='https://github.com/incrediblecrab/armchair-mathematics'
targets['turing']='https://www.trureturing.org/conjectures'
def fetch(t):
 key,url=t
 try:
  with urlopen(Request(url,headers={'User-Agent':'Research bibliography check'}),timeout=14) as f:
   data=f.read()
  Path('prior/'+key).write_bytes(data)
  print(key,len(data),flush=True)
 except Exception as e:print(key,str(e),flush=True)
if __name__=='__main__':
 with ThreadPoolExecutor(2) as pool:list(pool.map(fetch,targets.items()))
