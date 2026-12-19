# Try producing bands allowing variable heights at fixed packet counts.
from batch import *
def spec(p,m,k,f):
    H=15<<(m-3)
    a=k*p-H
    if not 0<=a<=3*k:return
    # choose ~1/4 of packets in heights 1,2 to permit mod 3 adjustments
    t1=min(k*f//100,(3*k-a)//2,a)
    t2=min(k*f//100,(a-t1)//2,(3*k-a-2*t1))
    while (t1+2*t2-a)%3:
        if t1:t1-=1
        elif t2:t2-=1
        else:return
    t3=(a-t1-2*t2)//3
    counts=k-t1-t2-t3,t1,t2,t3
    ls=tuple(sorted((p-j,j) for j,n in enumerate(counts) for _ in range(n)))
    return counts,(m,-1,ls)
def store(p,m,k,f):
    counts,key=spec(p,m,k,f)
    fn=f'wide/{p}_{m}_{k}_{f}.gz'
    if os.path.exists(fn):return counts
    signal.alarm(15)
    try:
        if not find(key):return
    except TimeoutError:return
    finally:signal.alarm(0)
    with gzip.open(fn,'wt',compresslevel=3) as out:json.dump(write(key),out,separators=(',',':'))
    return counts
if __name__=='__main__':
    a,b,d=map(int,sys.argv[1:])
    random.seed(a)
    for p in range(a,b,d):
        for m in (9,10,11,12):
            n=15<<(m-3)
            for k in range((n+p-1)//p,n//(p-3)+1):
                if not spec(p,m,k,20):continue
                print(p,m,k,store(p,m,k,20),flush=True)
