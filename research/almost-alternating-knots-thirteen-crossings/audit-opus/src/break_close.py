import json,ast,subprocess,snappy,collections
D=json.load(open('own_rows.json'));l=open('../break.log').read().splitlines()[-1];h=ast.literal_eval(l[l.index('NEGATIVES met ')+14:]);print(l[:260])
def F(p):return set(subprocess.run(['../../kcheck'],input=f"{len(p)} 0 {' '.join(str(x) for r in p for x in r)}\n",capture_output=True,text=True).stdout.split())
for k,rows in h.items():
    a=F(json.loads(D[k]['pd_notation']));C=collections.Counter()
    for r in rows:
        if len(r)==2:C['VOLUME MATCH']+=1;continue
        p=[[x+1 for x in c] for c in snappy.Link('DT:['+r[3].replace(' ',',')+']').PD_code()]
        # rotate so that each row starts at the incoming under-arc
        n=len(p);b=F(p);C['F agrees' if a&b else 'F differs']+=1
    print(k,len(rows),dict(C))
need=collections.defaultdict(list)
for q in map(str.split,open('../../forced')):need[q[1]].append(int(q[0]))
print('negatives with every row at v<=7:',sum(max(x)<=7 for x in need.values()),'rows at v<=7:',sum(v<=7 for x in need.values() for v in x))
