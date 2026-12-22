"""Tell the three 16-tetrahedron manifolds apart by first homology of all covers of degree <=5."""
import warnings; warnings.filterwarnings('ignore')
import snappy
from collections import Counter
S=['qLvLPLMALMQkcfhekjjkjlnonopoplluuaaaaqarrsrqfn','qLvLALMPLPQkcghfjjkjkmmpoonpphuphhehadlgibbrxa','qLvLvQzAzQQkaefhhiljopnopnopnjxwgkaliaattetixi']
if __name__=='__main__':
    for d in (2,3,4,5):
        inv=[Counter((str(C.homology()),C.num_cusps()) for C in snappy.Manifold(s).covers(d)) for s in S]
        print(d,[sum(i.values()) for i in inv],'all distinct' if inv[0]!=inv[1]!=inv[2]!=inv[0] else 'not all distinct')
        for i in inv: print('   ',sorted(i.items())[:6])
