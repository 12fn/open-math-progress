"""Independent workbook loader (own code)."""
import zipfile,re,json,pickle,os
from xml.etree import ElementTree as ET
N='{http://schemas.openxmlformats.org/spreadsheetml/2006/main}'
def rows():
    if os.path.exists('rows.pkl'): return pickle.load(open('rows.pkl','rb'))
    z=zipfile.ZipFile('../sources/table.xlsx')
    ss=[''.join(t.text or '' for t in si.iter(N+'t')) for si in ET.fromstring(z.read('xl/sharedStrings.xml')).iter(N+'si')]
    out=[];head=None
    for r in ET.fromstring(z.read('xl/worksheets/sheet1.xml')).iter(N+'row'):
        d={}
        for c in r.iter(N+'c'):
            v=c.find(N+'v')
            if v is None: continue
            d[re.match('[A-Z]+',c.get('r')).group()]=ss[int(v.text)] if c.get('t')=='s' else v.text
        if head is None: head=d;continue
        out.append({head[k]:v for k,v in d.items() if k in head})
    pickle.dump(out,open('rows.pkl','wb'));return out
if __name__=='__main__':
    R=rows();print(len(R));print(R[0]);
    for r in R:
        if r.get('name') in('L9a20{1}','L11n15{0}'):
            for k,v in r.items():print(k,':',v[:300])
