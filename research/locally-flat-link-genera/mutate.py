"""Run actual validation on damaged copies, in memory."""
from movies import replay,goal
from lee_check import certificate
from check import *
import copy
from congruence_check import verify_chain
from auxiliary_check import verify_aux
def main():
    C=json.load(open('certificates.json'));R=release();D={d['name']:d for d in workbook()}
    P=json.load(open("movies.json"));L=json.load(open("lee.json"))
    tests=collections.Counter()
    def reject(kind,func,*args):
        try:func(*args)
        except (AssertionError,ValueError,KeyError):tests[kind]+=1
        else:raise AssertionError((kind,args[0]['name']))
    chains=json.load(open("congruences.json"))
    aux=json.load(open("auxiliary.json"))
    for name,c in C.items():
        d=D[name]
        if name in aux:
            f=copy.deepcopy(aux[name]);f[0][0][0]+=1
            try:verify_aux(name,c["V"],f)
            except AssertionError:tests["auxiliary"]+=1
            else:raise AssertionError(name)
        chain=copy.deepcopy(chains[name]);chain[-1][0]=[0]*len(chain[-1])
        try:verify_chain(c['V'],parse(d['seifert_matrix']),chain)
        except AssertionError:tests['congruence']+=1
        else:raise AssertionError(name)
        def test(kind,X):reject(kind,verify,d,X,R,False)
        f=copy.deepcopy(c);f['V'][0][0]+=1
        test('form',f)
        if c['basis']:
            f=copy.deepcopy(c);f['basis'][0]=[0]*len(f['V'])
            test('subgroup',f)
        test(c['lower'][0],dict(c,lower=['sharp'] if c['lower'][0]!='sharp' else ['arf']))
        test('verdict',dict(c,top=9))
        reject('movie',replay,d,dict(top=goal(d),movie=P[name][:-1]))
        if name in L:
            v,a=copy.deepcopy(L[name])
            if a:a[0][1]*=-1
            else:v=-v
            try:certificate(d,R[0][name],[v,a],goal(d))
            except AssertionError:tests['Lee']+=1
            else:raise AssertionError(name)
    for name in annulus9.keys()|minor4.keys():
        d=D[name].copy();q=parse(d['pd_notation_vector'])
        q[0][1],q[0][3]=q[0][3],q[0][1]
        d['pd_notation_vector']=json.dumps(q)
        reject('PD',verify,d,C[name],R,False)
    for name in ['L9a20{1}','L10a69{1}']:
        c=copy.deepcopy(C[name]);c['lower'][1]=2
        reject('prime',verify,D[name],c,R,False)
    name='L10a69{1}';c=dict(movie=copy.deepcopy(P[name]),top=0);c['movie'][0][3][0][1]*=-1
    reject('dual path',replay,D[name],c)
    print('rejected',sum(tests.values()),dict(tests))
if __name__=='__main__':main()
