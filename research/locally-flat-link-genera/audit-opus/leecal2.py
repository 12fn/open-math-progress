from lee_own import *
rnd=random.Random(5);pool=[n for n in R if R[n]['smooth_four_genus'].isdigit()]
L=rnd.sample([n for n in pool if R[n]['smooth_four_genus']=='0'],40)+rnd.sample(pool,40)
bad=[];eq=0
for n in L:
    try:G=max(x[0] for x in bound(n).values())
    except AssertionError as e:print('skip',n);continue
    if G>int(R[n]['smooth_four_genus']):bad.append((n,G,R[n]['smooth_four_genus']))
    eq+=G==int(R[n]['smooth_four_genus']);print(n,G,R[n]['smooth_four_genus'],flush=True)
print('calibration n',len(L),'violations',bad,'sharp',eq)
