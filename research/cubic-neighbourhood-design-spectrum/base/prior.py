# Memory-only prior-work lookup. No responses are stored.
import urllib.request as u, re
urls = [
'https://arxiv.org/abs/2409.10159',
'https://api.openalex.org/works/W4412040841',
'https://api.openalex.org/works?filter=cites:W4412040841&select=title,doi',
'https://api.semanticscholar.org/graph/v1/paper/DOI:10.1002/jcd.21997/citations?fields=title,year,externalIds',
'https://api.semanticscholar.org/graph/v1/paper/ARXIV:2409.10159/citations?fields=title,year,externalIds',
'https://api.crossref.org/works/10.1002/jcd.21997',
'https://oeis.org/search?q=%22regular-graph+designs%22&fmt=json',
'https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=regular-graph%20designs',
'https://isitsolved.com/search?q=regular-graph+designs',
'https://isitsolved.com/sitemap.xml',
'https://lefttosolve.com/solved',
'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/data/statements.json',
'https://github.com/incrediblecrab/armchair-mathematics',
'https://www.trureturing.org/api/v1/index.json',
'https://papex.org/ai-claims',
'https://probxiv.com/collections/mathdb',
'https://aiproofwatch.com/sitemap.xml',
'https://frontierlog.ai/ai-math-results',
'https://github.com/FlareZ123/sniper/tree/main/problems',
'https://github.com/LuminaBench/solved-conjectures',
'https://itsdavis.com/solved-conjectures/',
'https://github.com/google-deepmind/formal-papers-2026',
'https://github.com/InfinitySpeed/mathematical-results',
'https://worldresearchstate.com/research/text/guide.json'
]
for url in urls:
 try:
  obj=u.urlopen(url,timeout=12).read().decode('utf8','replace')
  print(url,len(obj))
  exp=r'2409\.10159|jcd\.21997|regular[\s‐–_-]*graph[ _-]*design|neighbou?rhood[ _-]*design|forbes.{0,32}rutherford|rutherford.{0,32}forbes|cited_by_count.{0,8}|is-referenced-by-count.{0,8}'
  found=list(re.finditer(exp,obj,re.I))
  print(len(found),[obj[m.start()-15:m.end()+24] for m in found[:5]])
  if 'stackexchange' in url or 'semanticscholar' in url:print(obj[:140])
 except Exception as e: print(url,str(e))
