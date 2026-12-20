import urllib.request as u,json
for doi in ['10.37236/6394','10.3934/amc.2023024']:
 try:
    w=json.load(u.urlopen('https://api.openalex.org/works/https://doi.org/'+doi))
    wid=w['id'].split('/')[-1]
    print(w['title'],wid,w['cited_by_count'])
    r=json.load(u.urlopen('https://api.openalex.org/works?filter=cites:'+wid+'&per_page=100'))
    for x in r['results']: print(x['publication_year'],x['title'],x['doi'])
 except Exception as e:print(e)
for doi in ['10.37236/6394','10.3934/amc.2023024']:
 print('Citations to',doi)
 try:
    w=json.load(u.urlopen('https://api.semanticscholar.org/graph/v1/paper/DOI:'+doi+'?fields=title,citations.title,citations.externalIds'))
    for c in w['citations']:print(c['title'],c['externalIds'].get('DOI'))
 except Exception as e:print(e)
 try:
    w=json.load(u.urlopen('https://api.opencitations.net/index/v2/citations/doi:'+doi))
    for c in w: print(c['citing'])
 except Exception as e: print(e)
