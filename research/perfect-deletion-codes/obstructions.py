"""Small negative claims. Cross-check §9's reduction and validate the exhaustion transcript."""
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
import subprocess

def require(b):
    if not b:raise ValueError('bad obstruction certificate')

def links(vertices):
    # Three triples through 0, viewed as three unordered pairs on its neighbors.
    return {p for p in combinations_with_replacement(list(combinations(range(1,vertices),2)),3)
            if all(sum(x in e for e in p) in (0,2) for x in range(1,vertices))}

def factors(n):
    if n==0:return True
    for p in links(n):
        group={0}.union(*map(set,p))
        # A complete neighborhood forces this component by cubicity.
        require(len(group)==4 and set(p)==set(combinations(sorted(group-{0}),2)))
        if factors(n-len(group)):return True
    return False

def tight_ten():
    # Every equality pattern of a word uses at most five distinct labels.
    for w in product(range(5),repeat=5):
        b=set(combinations(w,2))
        if len(b)==10 and len(set(w))<5:
            require(w[0]==w[4] and len(set(w[:4]))==4)
    require(all(set(p)==set(combinations(sorted(set().union(*p)),2)) for p in links(10)))
    require(not factors(10) and factors(8) and factors(12))
    return 'excluded 10 10 by links'

def verify_lines(actual,claimed):
    require(actual==claimed)

if __name__=='__main__':
    actual=subprocess.check_output(['./exclude'],text=True).splitlines()+[tight_ten()]
    proof=Path('cert/exclusions').read_text().splitlines()
    verify_lines(actual,proof)
    print(*actual,sep='\n')
    for i in range(len(proof)):
        bad=proof.copy()
        bad[i]=bad[i].replace('excluded','attained').replace('positive control','excluded')
        try:verify_lines(actual,bad)
        except ValueError: continue
        raise RuntimeError('surviving mutation')
    print(len(proof),'changed verdicts rejected')
