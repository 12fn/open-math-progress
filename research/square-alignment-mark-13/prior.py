from urllib.request import Request, urlopen
from concurrent.futures import ThreadPoolExecutor
import json,re
urls=['https://api.openalex.org/works?filter=cites:W2522860835&select=id,title,doi','https://api.openalex.org/works?filter=cites%3AW2522860835&per_page=10','https://api.openalex.org/works/https://doi.org/10.1007/s12095-018-0281-x','https://api.openalex.org/works/W2522860835','https://api.semanticscholar.org/graph/v1/paper/DOI:10.1116/1.4967995?fields=title,citationCount,citations.title,citations.externalIds','https://arxiv.org/abs/1609.04530','https://arxiv.org/abs/1704.07667','https://lefttosolve.com/','https://lefttosolve.com/solved','https://www.trureturing.org/conjectures','https://sniper.astrocrash.net/','https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/queue.json']
for repo in ['FlareZ123/sniper','incrediblecrab/armchair-mathematics','InfinitySpeed/mathematical-results','google-deepmind/formal-papers']:
 urls.extend(['https://api.github.com/repos/'+repo+'/git/trees/HEAD?recursive=1','https://raw.githubusercontent.com/'+repo+'/HEAD/README.md'])
def check(url):
 try:
  s=urlopen(Request(url,headers={'User-Agent':'Bibliography review'}),timeout=20).read().decode()
  r=re.findall(r'.{0,32}(?:1609.04530|peak.?sidelobe|alignment.?mark|skirlo|optimal.?autocorrel|1\.4967995|W2522860835).{0,45}',s,re.I)
  if 'openalex' in url:
   d=json.loads(s)
   r.extend([d.get('title'),d.get('cited_by_count'),d.get('results')])
  if '/trees' in url:r.append(json.loads(s)['truncated'])
  if 'semanticscholar' in url:r.append(s[:700])
  if 'sniper' in url:r.extend(re.findall('href="([^"]+)"',s)[:20])
  print(url,len(s),r[:16],flush=True)
 except Exception as e:print(url,e,flush=True)
if __name__=='__main__':
 with ThreadPoolExecutor(3) as p:list(p.map(check,urls))
def lists(pair):
 repo,folder=pair
 try:
  a=json.load(urlopen('https://api.github.com/repos/'+repo+'/contents/'+folder,timeout=10))
  names=[v['name'] for v in a]
  print(repo,folder,len(a),names[:3],names[-3:],[n for n in names if re.search(r'1609.?04530|peak.?sidelobe|alignment.?mark|skirlo|optimal.?autocorrel|michel',n,re.I)])
 except Exception as e:print(e)
if __name__=='__main__':
 with ThreadPoolExecutor(3) as p:list(p.map(lists,[('FlareZ123/sniper','results'),('FlareZ123/sniper','problems'),('google-deepmind/formal-papers','PaperLib')]))
if __name__=='__main__':
 with ThreadPoolExecutor(3) as p:
  list(p.map(check,['https://raw.githubusercontent.com/FlareZ123/sniper/HEAD/results/README.md','https://raw.githubusercontent.com/google-deepmind/formal-papers/HEAD/formalization.yaml']))
  list(p.map(lists,[('FlareZ123/sniper','results/records'),('google-deepmind/formal-papers','PaperLib/Combinatorics')]))
