"""Verify inequalities as linear combinations. No imports from the solver."""
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys


def words(rest):
    if not rest:
        yield ''
    for x in rest:
        for tail in words(rest.replace(x,'')):
            yield x+tail


def verify(data):
    # Independent coverage test by five-element subsets, without computing h.
    expected=set()
    for n in (5,6,7):
        for word in words('0123456'[:n]):
            if any(a>b>c>d>e for a,b,c,d,e in combinations(word,5)):
                expected.add(word)
    if set(data)!=expected:
        raise ValueError('coverage')
    for word,(potentials,terms) in data.items():
        n=len(word)
        y=list(map(Fraction,potentials))
        if len(y)!=n or min(y)<0 or max(y)>Fraction(9,4):
            raise ValueError('potential')
        # Coefficients of sum y_i b_i - K, with b_i from the two prefixes.
        slack={}
        for i in range(n):
            for j in range(i+1,n):
                slack[i,j]=y[i]*(word[j]<=word[i])+y[j]*((word[i]<=word[j])-1)
                if word[j]<word[i]:
                    slack[i,j]-=1
        for a,b,c,q in terms:
            v=Fraction(q)
            if v<0:
                raise ValueError('negative multiplier')
            if not (0<=a<b<n and 0<=c<n and c not in (a,b)):
                raise ValueError('indices')
            i,j,k=sorted((a,b,c))
            if not word[i]>word[j]>word[k]:
                raise ValueError('outside decreasing triple')
            # Subtract v (D_ac + D_bc - D_ab) from the slack.
            slack[a,b]+=v
            slack[min(a,c),max(a,c)]-=v
            slack[min(b,c),max(b,c)]-=v
        if min(slack.values())<0:
            raise ValueError('coefficient')
    return len(expected)


if __name__=='__main__':
    file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('bounds.json')
    try:
        size=verify(json.loads(file.read_text()))
    except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError) as e:
        sys.exit('REJECT '+str(e))
    print('PASS',size,'permutations with a decreasing five, n <= 7, 8 K <= 9 R')
