"""Prove the graph bounds from single rational Khovanov cells."""
import json
from bounds import bracket
from verify import require
from homology import dimension
def prove(p,J,certificate):
    a,c=J
    require(bracket(p)==J,'Jones')
    result={}
    for m in (0,1):
        h=c[::-1] if m else c
        if abs(h[0])!=1:continue
        j=(-a-2*(len(c)-1) if m else a)-1
        i=certificate[str(m)]
        sign=(-1)**m
        if type(i)==list:
            require(len(set(i))==2 and all(dimension(p,sign*b,sign*j)>0 for b in i),"multiple cells")
            result[m]=(0,h)
            continue
        require(dimension(p,sign*i,sign*j)>0,'missing Kh cell')
        v=j+2-3*i
        require(v<=11,'vertex limit')
        result[m]=(v,h)
    require(len(certificate)==len(result),'bad sides')
    return result
def make(D):
    K=json.load(open('allcells.json'));J=json.load(open('jones.json'))
    goals={}
    with open('forced','w') as f:
        for k,cert in K.items():
            goals[k]=prove(D[k][2],J[k],cert)
            for m,(v,h) in goals[k].items():
                if v>=3:print(v,k,m,*h,file=f)
    return goals
if __name__=='__main__':print(len(make(json.load(open('rows.json')))))
