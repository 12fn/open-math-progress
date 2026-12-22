import os,random,sys
d,cnt,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); random.seed(seed); w=56; L='0123456789ABC'
sz=[os.path.getsize(f'{d}/{b}.bin')//w for b in range(512)]; tot=sum(sz)
for i in random.sample(range(tot),cnt):
    b=0
    while i>=sz[b]: i-=sz[b]; b+=1
    f=open(f'{d}/{b}.bin','rb'); f.seek(i*w); r=f.read(w)[1:]; v=[x for y in r for x in(y&15,y>>4)]
    print(' '.join([L[1:12]]+['0'+''.join(L[v[k*10+j]] for j in range(10)) for k in range(11)]))
