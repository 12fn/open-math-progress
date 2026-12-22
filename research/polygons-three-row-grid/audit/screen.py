"""Summarize downloaded public metadata. For research only. Not a priority oracle."""
from pathlib import Path
import re,json
folder=Path(__file__).with_name('pages')
for line in Path(__file__).with_name('urls.txt').read_text().splitlines():
    key,url=line.split()
    p=folder/key
    if not p.exists():
        print(key,'unavailable')
        continue
    text=p.read_text(errors='replace')
    try:
        data=json.loads(text)
    except ValueError:
        data={}
    if key in ('ss','ssHe','ssarxiv','ssbulk','ss2','openalex','hecites'):
        print(key,str(data)[:1100])
    elif key.startswith(('claims','board')):
        print(key,str(data)[:300])
    elif key in ('datacite','dgrid','dhe','dreflection','dalt','dnum'):
        items=data.get('data',[])
        if isinstance(items,dict):items=[items]
        print(key,data.get('meta',{}).get('total'),[(d['id'],d['attributes']['titles'][0]['title']) for d in items])
    elif key in ('zenodo','zgrid','zalt','zthree'):
        print(key,data.get('hits',{}).get('total'))
    else:
        hits = list(re.finditer(r'A331235|grid polygon(?:ali)?[sz]ations|three.row.{0,50}polygon|grid polygons|66[.]271132|polygonalizations.{0,100}grid|No (?:pull requests|results) matched|0 results',text,re.I))
        print(key,len(hits),[text[m.start()-28:m.end()+24] for m in hits[:4]])
