import json,subprocess
D=json.load(open('own_rows.json'))
def F(vec,a,z,M=2**64):
    vec=json.loads(vec)
    ia=pow(a,-1,M);iz=pow(z,-1,M);p=lambda b,i,e:pow(b if e>=0 else i,abs(e),M);t=0
    for n,row in enumerate(vec[2:],vec[0]):
        for i,c in enumerate(row[2:]):t+=c*p(a,ia,row[0]+i)*p(z,iz,n)
    return t%M
N=[l.split('\t')[0] for l in open('../../results.tsv')][1:];ks=[k for k in N if D[k]['kauffman_polynomial_vector']][::6]
def run(b,fl):return subprocess.run(['../../'+b],input=''.join(f"{len(p)} {fl} {' '.join(map(str,sum(p,[])))}\n" for p in(json.loads(D[k]['pd_notation']) for k in ks)),capture_output=True,text=True).stdout.splitlines()
A=run('kcheck',0);B=run('qpoly',0);i3=pow(3,-1,2**64)
print(len(ks),'knots; F agrees',sum(set(map(int,a.split()))=={F(D[k]['kauffman_polynomial_vector'],3,5),F(D[k]['kauffman_polynomial_vector'],i3,5)} for k,a in zip(ks,A,strict=True)),'Q agrees',sum(int(b)==F(D[k]['kauffman_polynomial_vector'],1,3) for k,b in zip(ks,B,strict=True)))
