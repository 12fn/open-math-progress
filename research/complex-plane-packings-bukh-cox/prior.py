"""Optional live citation-index checks for the prior-work log. Reads only, no files written."""
from json import load
import re
from urllib.request import urlopen

def get(url):
    return load(urlopen(url,timeout=15))

ids=['W2793492344','W2960329134','W1966907097','W1966208803','W2914582675']
seen={}
for w in ids:
    try:
        doi=get('https://api.openalex.org/works/'+w)['doi'].split('doi.org/')[-1]
        print(w,doi)
    except Exception as e:
        print(e)
        continue
    try:
        r=get('https://api.openalex.org/works?filter=cites:'+w+'&per_page=200')
        print('OA',r['meta']['count'],len(r['results']))
        for p in r['results']:
            title=p.get('title') or ''
            abstract=' '.join((p.get('abstract_inverted_index') or {}).keys())
            seen[title.lower()]=abstract
    except Exception as e: print('OA',e)
    try:
        c=get('https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'/citations?fields=title,abstract,year,externalIds&limit=1000')
        print('SS',len(c['data']),sum(bool(d['citingPaper'].get('abstract')) for d in c['data']))
        for d in c['data']:
            p=d['citingPaper']
            title=(p.get('title') or '').lower()
            seen[title]=p.get('abstract') or seen.get(title,'')
    except Exception as e: print('SS',e)
print('unique lowercased titles',len(seen),'have abstract',sum(map(bool,seen.values())))
for t,a in sorted(seen.items()):
    if re.search(r'grassmann|fubini|pl.ck|determinant|subspace pack|bukh|coherence|packing|fusion frame|codebook|projective|exterior|antipodal|equiangular',t+' '+a,re.I):
        print(t)
