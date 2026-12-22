"""Audit: read Tables 4, 10, 11 (bold = home) straight from the PDF text layer, compare to the
certificates and recompute the norms from the definition. usage: tables_from_pdf.py t.xml certdir
(t.xml from: pdftohtml -xml -i -f 2 -l 5 paper.pdf t)"""
import re,sys,collections
xml=open(sys.argv[1]).read(); cert=sys.argv[2]
def items(page,lo,hi,l,r):
    body=xml.split(f'<page number="{page}"')[1].split('</page>')[0]; out=collections.defaultdict(list)
    for m in re.finditer(r'<text top="(\d+)" left="(\d+)" width="\d+" height="12" font="\d+">(.*?)</text>',body):
        t,x,s=int(m[1]),int(m[2]),m[3]; raw=re.sub('<.*?>','',s).strip()
        if lo<=t<=hi and l<=x<=r and raw.replace(' ','').isdigit():
            for d in raw.split(): out[t].append((x,(int(d) or 10)*(1 if '<b>' in s else -1)))
    rows=[]
    for t in sorted(out): rows.append([d for x,d in sorted(out[t],key=lambda z:z[0])])
    return rows
def norm(R):
    n=len(R);m=n-1;h={}
    for i in range(n):
        row=R[i]; assert len(row)==2*m,(i,len(row))
        assert sorted(map(abs,row[:m]))==sorted(map(abs,row[m:]))==[j+1 for j in range(n) if j!=i]
        for t in range(2*m):
            j=abs(row[t])-1; assert R[j][t]==(-(i+1) if row[t]>0 else i+1)
            if row[t]>0: assert (i,j) not in h; h[i,j]=t
            if t%2: assert row[t]*row[t-1]<0
            if t: assert abs(row[t])!=abs(row[t-1])
    H=collections.Counter(abs(abs(h[i,j]-h[j,i])-m) for i in range(n) for j in range(i)); return sum(k*v for k,v in H.items()),dict(sorted(H.items()))
def load(n): return [list(map(int,l.split())) for l in open(f'{cert}/S{n}.txt')]
if __name__=='__main__':
    import json
    cfg=json.loads(sys.argv[3])
    for n,parts in cfg.items():
        n=int(n); R=None
        for p in parts:
            rows=[r[1:] for r in items(*p) ]          # drop the row label
            rows=[r for r in rows if len(r)>=9]
            assert len(rows)==n,(n,len(rows),[len(r) for r in rows])
            R=rows if R is None else [a+b for a,b in zip(R,rows)]
        print(n,'PDF == certificate:',R==load(n),'norm, distribution',norm(R))
