"""Negative tests. Deliberately corrupt real certificates, including planar but illegal steps."""
import copy,json,sys,io,os,tempfile
import verify,bounds,force,medial,graphverify,report
from verify import require

def reject(why,fn,*args):
    try:fn(*args)
    except ValueError as e:
        print('rejected',why,'-',e)
        return
    raise RuntimeError('accepted '+why)
def flip(w,i):
    return [4*(x//4)+(x+1)%4 if x//4==i else x for x in w]
def main():
    D=json.load(open('rows.json'));P={k:(p,f) for k,p,f in map(json.loads,open('ends.jsonl'))}
    W=dict(map(json.loads,open('certs.jsonl')))
    for k in ('12n_370','12n_488'):
        p=D[k][2];q,f=P[k]
        verify.check(p,W[k],q,f)
        reject(k+' missing step',verify.check,p,W[k][:1]+W[k][2:],q,f)
        reject(k+' wrong crossing',verify.check,p,W[k],q,[0])
        z=copy.deepcopy(q);z[0],z[1]=z[1],z[0]
        reject(k+' permuted endpoint',verify.check,p,W[k],z,f)
        corrupt=copy.deepcopy(W[k]);corrupt[-2][0]=corrupt[-2][1]
        reject(k+' repeated strand',verify.check,p,corrupt,q,f)
    reject('foreign starting PD',verify.check,D['12n_488'][2],W['12n_370'],*P['12n_370'])
    # Both diagrams still spherical. Change the height data at the
    # exceptional corner before and after the swap, forcing a cyclic triangle.
    w,z=W['12n_370'][:2]
    f=next(f for f in verify.regions(w) if 1 in f)
    require(len(f)==3,'expected triangle')
    corner=next(x for x in f if sum(y%2==x%2 for y in f)==1)
    u,r=flip(w,corner//4),flip(z,corner//4)
    verify.regions(u);verify.regions(r)
    reject('cyclic triangle',verify.step,u,r)
    for path in W.values():
        for w,z in zip(path,path[1:]):
            if len(z)==len(w)+4:
                require(verify.step(w,z)=='+2','expected bigon')
                r=flip(z,len(w)//2)
                verify.regions(r)
                reject('alternating bigon',verify.step,w,r)
                break
        else:continue
        break
    else:raise ValueError('no type II test')
    J=json.load(open('jones.json'));k='11n_95';p=D[k][2]
    j=copy.deepcopy(J[k]);j[1][0]+=1
    reject('altered Jones end',bounds.lower,k,p,'Jones',j)
    reject('fake width',bounds.verify,D['13n_3663'][2],[(0,1),(1,1)],False)
    k='11n_118';cert=json.load(open('allcells.json'))[k]
    force.prove(D[k][2],J[k],cert)
    reject('fake Kh degree',force.prove,D[k][2],J[k],{'1':-20})
    if '--independent' in sys.argv:
        from independent import validate
        k='12n_370'
        validate(D[k][2],*P[k])
        reject('independent switch',validate,D[k][2],P[k][0],[0])
        reject('independent knot',validate,D['11n_118'][2],*P[k])
    cert=json.load(open('graph_manifest.json'))
    graphverify.bind(cert)
    with tempfile.TemporaryDirectory(dir='.') as d:
        path=os.path.join(d,'missing')
        with open(path,'wb') as out:out.writelines(open('b4','rb').readlines()[1:])
        reject('missing survivor',graphverify.match,path,cert['b4'])
    good=open('results.tsv').read()
    reject('wrong result row',report.compare,good.replace('\tyes\t','\tno\t',1),good)
    T=json.load(open('planes.json'))
    for key,order in T.items():
        if type(order)!=list:continue
        v,s=map(int,key.split('-'))
        E=medial.parse(v,'x k '+str(s)+' 0'+' 1'*s.bit_count())[2]
        medial.medial(v,E,order)
        order[0].pop()
        reject('corrupt embedding',medial.medial,v,E,order)
        break
    reject('fake subdivision',medial.nonplanar,{(0,1):1},{'edges':[[0,1]]})
if __name__=='__main__':main()
