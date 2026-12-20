# Public pages and problem records, plain HTTP GETs only.
import urllib.request as u, re, html
urls=[
'https://github.com/incrediblecrab/armchair-mathematics',
'https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/README.md',
'https://github.com/Foundation-0/gfq-codes/tree/main/results',
'https://raw.githubusercontent.com/Foundation-0/gfq-codes/main/README.md',
'https://isitsolved.com/claims',
'https://lefttosolve.com/sitemap.xml',
'https://www.trureturing.org/research',
'https://mathdb.com/database?tag=linear-codes',
'https://aiproofwatch.com/archive',
'https://papex.org/ai-claims',
'https://oeis.org/search?q=linear+codes+GF%289%29&fmt=text',
'https://mathoverflow.net/search?q=%22Griesmer%22+%22GF%289%29%22',
'https://proofxiv.org/problems/minimum-length-n-q-4-d-of-linear-codes-over-gf-8-and-gf-9-maruta-s-tables'
]
expr=r'(?i)Griesmer|gf9.n29|\b29,\s*4,\s*24\b|GF\(9\)|\b28,\s*3,\s*24\b|\bPG\(3,\s*9\)|-linear-codes'
for url in urls:
 print(url,flush=True)
 try:
    buf=u.urlopen(url,timeout=14).read().decode('utf8',errors='replace')
    s=html.unescape(re.sub('<[^>]+>', ' ',buf))
    print(len(buf),len(re.findall(expr,s)),[x[:140] for x in re.findall('.{0,30}(?:'+expr[4:]+').{0,100}',s,re.I)[:5]])
    if 'sitemap.xml' in url:
        for l in re.findall('<loc>([^<]+)</loc>',buf):
            if l.startswith('https://lefttosolve.com/') and 'problem' in l:
                data=u.urlopen(l,timeout=25).read().decode()
                print(l,len(data),re.findall('(?i)<loc>[^<]*(?:griesmer|gf9|linear-codes|pg-3-9|29-4-24)[^<]*</loc>',data)[:12])
 except Exception as e: print(e)
