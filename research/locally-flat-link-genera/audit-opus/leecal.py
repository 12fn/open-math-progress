from lee_own import *
rnd=random.Random(77);pool=[n for n in R if R[n]['smooth_four_genus'].isdigit()]
L=rnd.sample([n for n in pool if R[n]['smooth_four_genus']=='0'],150)+rnd.sample(pool,150)
bad=[];eq=0
for n in L:
    try:G=max(x[0] for x in bound(n).values())
    except AssertionError as e:print('skip',n);continue
    if G>int(R[n]['smooth_four_genus']):bad.append((n,G,R[n]['smooth_four_genus']))
    eq+=G==int(R[n]['smooth_four_genus'])
print('calibration n',len(L),'violations',bad,'sharp',eq)
