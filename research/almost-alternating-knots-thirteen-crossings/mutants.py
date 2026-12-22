"""Section 4: no knot treated by the graph argument shares its Kauffman
polynomial values with a prime alternating knot through thirteen crossings.

The knots and polynomials come from the pinned KnotInfo workbook (data.zip).
The values are taken at (3,5) and (1/3,5) modulo 2^64, which covers mirrors.
"""
import json
from extract import read
from verify import require

M=2**64

def value(vector,a,z):
    vector=json.loads(vector)
    ia,iz=pow(a,-1,M),pow(z,-1,M)
    power=lambda b,i,e:pow(b if e>=0 else i,abs(e),M)
    total=0
    for n,row in enumerate(vector[2:],vector[0]):
        for i,c in enumerate(row[2:]):
            total+=c*power(a,ia,row[0]+i)*power(z,iz,n)
    return total%M

def pair(vector):
    return {value(vector,3,5),value(vector,pow(3,-1,M),5)}

if __name__=='__main__':
    rows=read();next(rows)
    polynomial={};alternating=[]
    for d in rows:
        if not d['name'] or int(d['crossing_number'])<3:continue
        require(d['kauffman_polynomial_vector'],'missing polynomial '+d['name'])
        polynomial[d['name']]=d['kauffman_polynomial_vector']
        if d['alternating']=='Y':alternating.append(d['name'])
    require(len(alternating)==6729,'number of alternating knots')
    known={}
    for k in alternating:
        for x in pair(polynomial[k]):known.setdefault(x,[]).append(k)
    negative=[l.split('\t')[0] for l in open('results.tsv').read().splitlines()[1:] if l.split('\t')[3]=='no']
    require(len(negative)==346,'number of negatives')
    hits=[(k,known[x]) for k in negative for x in pair(polynomial[k]) if x in known]
    require(not hits,'coincidence '+str(hits))
    # The comparison must notice an alternating knot.
    require(all(x in known for x in pair(polynomial['3_1'])),'control')
    print('alternating knots',len(alternating),'negatives',len(negative),'coincidences',len(hits))
