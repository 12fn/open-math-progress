"""Reconstruct the per-side graph audit from verified intermediate files."""
import csv,json,sys,io,collections
from verify import require
from graphverify import bind
def table():
    bind(json.load(open('graph_manifest.json')))
    cert=json.load(open('allcells.json'))
    J=json.load(open('jones.json'))
    R=json.load(open('planes.json'))
    counts=collections.Counter()
    stage=collections.Counter()
    raw=collections.Counter()
    for v in range(3,12):
        for l in open('b'+str(v)):
            label,key,h,r,*c=l.split()
            require(label=='survivor' and int(r)==0 and sum(map(int,c))<32,'unresolved family')
            raw[key]+=1
            if type(R[str(v)+'-'+h])==dict:continue
            counts[key]+=1
    out=io.StringIO()
    w=csv.writer(out,delimiter='\t',lineterminator='\n')
    w.writerow(['knot','mirror','c0','c1','j0_if_possible','i_cells','v','L','congruence_rows','planar_rows','last_test_needed'])
    for k,sides in cert.items():
        a,z=J[k]
        for m in (0,1):
            h=z[::-1] if m else z
            j=(-a-2*(len(z)-1) if m else a)-1
            s=k+'/'+str(m)
            v=L=''
            cells=sides.get(str(m))
            if abs(h[0])!=1:
                reason='nonunit';j=''
            elif type(cells)==list:reason='multiple cells'
            else:
                v=j+2-3*cells
                L=v-1+h[0]*h[1]
                reason=('v<3' if v<3 else 'support or congruence' if not raw[s]
                        else 'nonplanar' if not counts[s] else 'skein')
            w.writerow([k,m,*h[:2],j,cells,v,L,raw[s],counts[s],reason])
            stage[reason]+=1
    print('sides',stage,'survivor rows',sum(raw.values()),'planar',sum(counts.values()),'target knots with planar rows',len({s.split('/')[0] for s in counts}))
    return out.getvalue()
if __name__=='__main__':
    t=table()
    if sys.argv[1:]==['--write']:open('sides.tsv','w').write(t)
    else:
        a=open('sides.tsv').read()
        require(a==t,'incorrect side table')
        try:require(a.replace('11n_118','11n_119',1)==t,'changed row')
        except ValueError as e:print('rejected',e)
        else:raise ValueError('mutation test failed')
