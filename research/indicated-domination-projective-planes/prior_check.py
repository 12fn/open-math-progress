"""Optional read-only repeat of direct prior-work lookups. No GitHub API."""
import requests
import re
from urllib.parse import quote
from html import unescape

def inspect(url):
    print(url, flush=True)
    try:
        r = requests.get(url,timeout=12,allow_redirects=False)
        print(r.status_code, r.headers.get("Location",""))
        if r.status_code!=200:
            return
        if 'application/json' in r.headers.get('Content-Type',''):
            d=r.json()
            if 'results' in d:
                for w in d['results']:
                    print(w['title'],w['id'],w['doi'])
                    ab = w.get('abstract_inverted_index') or {}
                    print('Abstract terms relevant to scope:',[word for word in ab if word.lower() in
                        ('projective','plane','planes','dense','dense-range','indicated')])
            print({key:d[key] for key in ['id','title','cited_by_count','citationCount','citations'] if key in d})
            return
        src = re.sub(r'<(style|script)\b.*?</\1>', ' ',r.text,flags=re.S|re.I)
        txt = ' '.join(unescape(re.sub(r'<[^>]+>',' ',src)).split())
        words = ['No results', 'no matches','no search results','no results found','0 results',
                 'do not match anything','Nothing found','no sequence','no data','no page','No such question','[v1]','[v2]','sign in to search']
        print([w for w in words if w.lower() in txt.lower()])
        print(re.findall(r'.{0,18}(?:Heawood|indicated domination|2611[.]38026|[0-9]+ results for).{0,60}',txt,re.I)[:6])
    except Exception as ex:
        print(str(ex)[:160])

if __name__=='__main__':
    for url in [
        'https://arxiv.org/abs/2611.38026',
        'https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2611.38026',
        'https://api.semanticscholar.org/graph/v1/paper/arXiv:2611.38026?fields=title,citationCount,citations.title',
        'https://scholar.google.com/scholar?q=%22The+Heawood+graph+and+the+indicated+domination+game%22',
        'https://lefttosolve.com/p/arxiv-2611.38026',
        'https://api.openalex.org/works?filter=cites:W7242000706',
        'https://zenodo.org/records/25029545',
        'https://isitsolved.com/search?q=arXiv%3A2611.38026',
        'https://isitsolved.com/search?q=indicated%20domination',
        'https://isitsolved.com/search?q=Heawood',
        'https://itsdavis.com/solved-conjectures/',
        'https://mathoverflow.net/search?q=%22indicated+domination%22',
        'https://oeis.org/search?q=%22arXiv%3A2611.38026%22',
        'https://oeis.org/search?q=8%2C13%2C21%2C31%2C57',
    ]: inspect(url)
    for base in ['https://oeis.org/search?q=','https://mathoverflow.net/search?q=']+[
        'https://github.com/'+r+'/issues?q=' for r in [
           'lefttosolve2/open-math-agents','incrediblecrab/armchair-mathematics',
           'the-omega-institute/trureturing','LuminaBench/solved-conjectures']]:
        for term in ('2611.38026','"indicated domination"'):
            inspect(base+quote(term))
