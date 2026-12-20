import dp
r=0.7926297396813962
N=400
# (a) t<=r: every nonpath loses, all n<=N
worst=-1e9
for t in [0.05*i for i in range(1,16)]+[0.78,0.79,0.7926,r-1e-12,r]:
    h=dp.maxH(t,N); m=max(h[10:]); worst=max(worst,m)
    assert m<0,(t,m)
print('max over n in [10,%d], t in grid (0,r]: max nonpath H ='%N,worst)
# (b) s_n by bisection on the DP
def s(n,Nn):
    lo,hi=r,1.0
    assert dp.maxH(lo,Nn)[n]<0 and dp.maxH(hi,Nn)[n]>=0
    for _ in range(45):
        mid=(lo+hi)/2
        if dp.maxH(mid,Nn)[n]>=0: hi=mid
        else: lo=mid
    return hi
prev=9
for n in [10,13,15,16,18,20,25,30,40,50,60,80,100,117,150,200,300,400]:
    sn=s(n,n); print(n,'s_n=%.10f alpha~(n)=%.10f'%(sn,-sn),flush=True); assert sn<=prev+1e-12 and sn>r; prev=sn
# (c) no-return check on grid above s_n for n=60
sn=s(60,60)
for t in [sn+0.001*i for i in range(1,400)]: assert dp.maxH(t,60)[60]>0
print('n=60: positive on grid (s_n, s_n+0.4]')
