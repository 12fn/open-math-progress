import hashlib
import xml.etree.ElementTree as et,zipfile,io,re,collections,json,ast
def read():
 z=zipfile.ZipFile(io.BytesIO(zipfile.ZipFile('data.zip').read('knotinfo_data_complete.xlsx')))
 ss=[''.join(x.itertext()) for x in et.fromstring(z.read('xl/sharedStrings.xml'))]
 for _,x in et.iterparse(z.open('xl/worksheets/sheet1.xml')):
    if not x.tag.endswith('}row'):continue
    cells={re.sub('[0-9]','',c.get('r')):ss[int(c[0].text)] if c.get('t')=='s' else c[0].text for c in x if len(c)}
    x.clear()
    if 'head' not in locals():
        head=cells
        print({k:v for k,v in head.items() if re.search('name|altern|turaev|pd_|crossing|arc_index|braid_index',v)})
        continue
    yield {v:cells.get(k,'') for k,v in head.items()}
if __name__=='__main__':
 with open('data.zip','rb') as f:
    if hashlib.file_digest(f,'sha256').hexdigest()!='b69dcf6afe5e48c32fe20508ec530253d855387ffb60e41a7c7a915c1c791d93':
        raise ValueError('different KnotInfo snapshot')
 it=read();next(it)
 rows=list(it)
 print(len(rows),rows[-1]['name'])
 print(collections.Counter((d['name'].split('n_')[0] if 'n_' in d['name'] else 'other',d['almost_alternating'],d['turaev_genus']) for d in rows))
 print([(d['name'],d['almost_alternating'],d['turaev_genus'],d['braid_index'],d['arc_index'],d['pd_notation'][:80]) for d in rows if d['name'] in ['12n_370','12n_488','13n_1']])
 data={}
 kh={}
 with open('input','w') as f:
    for d in rows:
        if not d['name']:continue
        n=int(d['crossing_number'])
        if n>=11 and 'n_' not in d['name'] or n<11 and d['alternating']!='N':continue
        pd=ast.literal_eval(d['pd_notation'])
        if len(pd)!=n or d['name'] in data:raise ValueError('PD length or duplication')
        data[d['name']]=[d['almost_alternating'].strip(),d['turaev_genus'],pd]
        kh[d["name"]]=[d.get("volume"),d.get("khovanov_unreduced_integral_vector"),d.get("jones_polynomial_vector")]
        print(d['name'],n,*sum(pd,[]),file=f)
 print(len(data),[k for k,(a,g,p) in data.items() if g=='[1,2]'])
 json.dump(data,open('rows.json','w'))
 json.dump(kh,open('kh.json','w'))
