"""The two five-block tests with isl. Second route for twotests.py. L is the length F of the paper, b is y."""

from pinned import isl, need

# Splitting a gap of at least two between long alternating intervals.
S = isl.Set("{[L,g]:L>=35 and 2<=g and 11g<=L}")
W = isl.Set("{[L,g]:exists y: y%2=1 and 3y<L and L+2<=4y<=L+18 and g<y and 4y!=L+g}")
need((S - W).is_empty(), "test")
print("first test: passed")
# Nearest additional defect at distance d>=2 on a flank of length T.
S = isl.Set("{[L,g,d,T]: L>=70 and 0<=g<=1 and 2<=d<T and d<L-10 and 4T>=L+24}")
W = isl.Set(
    """{[L,g,d,T]:exists b,h : b%2=1 and 1<=h<b and h<d<h+b<=T and 3b-h<L and L+g<4b-h and 2*(4b-h-L-g)<=L and d!=b and d!=4b-L-g and 3b!=L+g}"""
)
need((S - W).is_empty(), "test")
print("second test: passed")
