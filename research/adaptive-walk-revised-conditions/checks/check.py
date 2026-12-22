"""Standalone exhaustive verifier. No imports from the generator."""
import json
from fractions import Fraction as Q
import sys

def require(ok, message):
    if not ok:
        raise ValueError(message)

def verify(row,n):
    # No numeric coercion in submitted lists or integer fields.
    def match(key,value):
        require(json.dumps(row[key])==json.dumps(value), f'n={n} bad {key}')
    match('n',n)
    m = 1
    while 2*m <= n+1:
        m *= 2
    match('m',m)
    labels = (list(range(1,m))*n)[:n]
    match('columns',labels)
    masks = []
    bit = 1
    while bit < m:
        masks.append(sum(2**j for j,c in enumerate(labels) if c & bit))
        bit *= 2
    size = 1 << n
    vertices = range(size)
    code = [x for x in vertices if all((x&r).bit_count()%2==0 for r in masks)]
    match('peaks',code)
    scale = 100*size
    raw = [x%2 for x in vertices]
    for x in code:
        raw[x] += 2
    score = [scale*raw[x]+x for x in vertices]
    require(len(set(score)) == size,'ties')
    histogram = [[0]*4 for _ in range(4)]
    dest = list(vertices)
    differences = [0,0]
    # Scan each undirected edge once. Obtain covariance from squared differences.
    for j in range(n):
        step = 2**j
        for lo in range(0,size,2*step):
            for a in range(lo,lo+step):
                b = a+step
                u,v = raw[a],raw[b]
                require(min(u,v)<2,'adjacent codewords')
                histogram[u][v] += 1
                histogram[v][u] += 1
                differences[0] += (u-v)**2
                differences[1] += (score[a]-score[b])**2
                if score[dest[a]] < score[b]:
                    dest[a] = b
                if score[dest[b]] < score[a]:
                    dest[b] = a
    match('directed',histogram)
    require([x for x in vertices if dest[x]==x]==code,'wrong peak set')
    require(all(dest[dest[x]]==dest[x] for x in vertices),'walk exceeds one')
    lengths = [int(dest[x]!=x) for x in vertices]
    match('walks',[lengths.count(0),lengths.count(1)])
    match('density',str(Q(len(code),size)))
    match('length',str(Q(sum(lengths),size)))
    require(m*len(code)==size,'density formula')
    for name,values,delta,unit in [('covariance',raw,differences[0],1),
                                    ('ranked_covariance',score,differences[1],scale)]:
        var = Q(sum(x*x for x in values),size) - Q(sum(values),size)**2
        cov = (var-Q(delta,n*size))/unit**2
        match(name,str(cov))
        require((cov>0 if n>=7 else cov<0),'wrong sign')
        if unit==1:
            require(cov==Q(n-2,4*n)-Q(4,m*m),'covariance formula')
        else:
            change = Q(n-2,n)*(Q(1,200*size)+Q(size**2-1,12*scale**2))
            require(cov==Q(row["covariance"])+change,"rank correction")
    print(n,row['density'],row['length'],row['covariance'],row['ranked_covariance'])

def unique(items):
    require(len(dict(items))==len(items),'duplicate key')
    return dict(items)

def check(file):
    records=json.load(file,object_pairs_hook=unique)
    sizes=(5,7,8,10,12,15,16)
    require(type(records)==list and len(records)==len(sizes),'bad case count')
    keys=set('n m columns peaks directed walks density length covariance ranked_covariance'.split())
    for n,row in zip(sizes,records):
        require(type(row)==dict and set(row)==keys,'bad fields')
        verify(row,n)

if __name__=='__main__':
    try:
        with open(sys.argv[1],encoding='utf-8') as f:
            check(f)
    except (ValueError,KeyError,TypeError) as e:
        sys.exit('REJECT '+str(e))
    print('ACCEPT')
