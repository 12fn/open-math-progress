"""Optional online prior-work check. Only read metadata and indexes, in memory."""
import urllib.request as req, re, json, concurrent.futures as cf
urls = dict(line.strip().split() for name in ['references','more','sites'] for line in open('base/sources/audit/'+name) if line.strip())
keys='openalex.json cites.json semanticscholar.json citer1.json citer2.json arxiv2.html arxiv3.html left.html left_index.json armchair.md tru.html other3.md other4.md'.split()
sources={k:urls[k] for k in keys}
sources.update(deep='https://raw.githubusercontent.com/google-deepmind/formal-papers/main/README.md',morecites='https://api.openalex.org/works?filter=cites:W4200157281&select=id,title,doi',arxiv='https://arxiv.org/search/?query=benzenoid+AND+domination&searchtype=all',truindex='https://raw.githubusercontent.com/the-omega-institute/trureturing/main/README.md')
for repo, files in [('InfinitySpeed/mathematical-results',['results/solved-questions.md','results/by-topic.md']),('FlareZ123/sniper',['results/README.md','problems/README.md']),('lefttosolve2/open-math-agents',['data/catalog.json','data/settled_elsewhere.json'])]:
 for path in files:
  sources[repo+'/'+path]='https://raw.githubusercontent.com/'+repo+'/main/'+path
sources['leftAPI']='https://api.github.com/repos/lefttosolve2/open-math-agents/contents/data/statements.json'
sources['ttAPI']='https://api.github.com/repos/the-omega-institute/trureturing/contents/Problems'
sources['ttissues']='https://api.github.com/search/issues?q=repo:the-omega-institute/trureturing+catacondensed'
for year in range(2022,2027):
 sources[str(year)]='https://raw.githubusercontent.com/google-deepmind/formal-papers-'+str(year)+'/main/README.md'
for i in range(16):
 sources["dm"+str(i)]=f"https://google-deepmind.github.io/formal-papers/data/catalog/c_{i}.json"
def check(kv):
 k,url=kv
 try:
  with req.urlopen(req.Request(url, headers={"Accept":"application/vnd.github.raw+json"} if k=="leftAPI" else {}),timeout=40) as f: b=f.read().decode('utf8','replace')
  s=f'{k} {len(b)} chars '
  if k in ['openalex.json','citer1.json','citer2.json']:
   d=json.loads(b)
   s+=str((d['title'],d['cited_by_count'],'https://openalex.org/W4200157281' in d['referenced_works']))
  elif k in ['cites.json','morecites','semanticscholar.json']:
   d=json.loads(b)
   s+=str([p['title'] for p in d.get('results',d.get('citations'))])
  else:
   hits=list(re.finditer(r'catacondens|benzenoid|hexagonal.?(?:systems?|chains?)|independent.?domination|almalki|kaemawichanurat|math10010067',b,re.I))
   s+=str(len(hits))+' hits '+str([' '.join(b[m.start()-40:m.end()+60].split()) for m in hits[:6]])
   if k.startswith('arxiv'): s+=str(re.findall(r'(?i)Showing [^<]{0,180}|Sorry[^<]{0,100}',b)[:2])
   if k in ['deep','other3.md','other4.md','armchair.md','truindex']: s+=' '+str([x[:160] for x in b.splitlines() if re.search('index|catalog|json|csv|solved',x,re.I)][:8])
  return s
 except Exception as e: return k+' '+str(e)
if __name__=='__main__':
 with cf.ThreadPoolExecutor(3) as p:
  for out in p.map(check,sources.items()): print(out,flush=True)
