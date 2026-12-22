"""Skeletons with 10 leaves, one vertex of degree 2, eight of degree 3 (19 vertices): sum of 1/|Aut|."""
import networkx as nx
from fractions import Fraction as Q
from math import factorial
from b2_brute4 import aut
s=Q(0);c=0
for T in nx.nonisomorphic_trees(19):
    d=sorted(x for _,x in T.degree())
    if d==[1]*10+[2]+[3]*8: s+=Q(1,aut(T)); c+=1
print('skeletons',c,'sum 1/Aut',s,'claimed',Q(factorial(17),factorial(10)*factorial(8)*2**8))
