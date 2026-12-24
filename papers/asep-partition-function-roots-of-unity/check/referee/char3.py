# Remark 11: the converse needs characteristic 0. q = -1, al be = -ga de, r = 4, n = 2. Needs sympy.
# Written by the AI referee of the notes behind the paper; only labels and comments were adapted.
from sympy import ring, ZZ
from definition import weights_by_tableaux as W, words
R,x,b,d=ring('x b d',ZZ)
Z=R(0); nz3=0
for w in words(2,4):
    p=W(w,x*d,b,-x*b,d,-1); p=R(p); Z+=p; nz3+=any(c%3 for c in p.coeffs())
print('al = x de, ga = -x be. Z =',Z); print('over Z nonzero:',Z!=0,'| all coefficients divisible by 3:',all(c%3==0 for c in Z.coeffs()),'| words with weight nonzero mod 3:',nz3)
