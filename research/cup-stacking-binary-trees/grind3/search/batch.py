from rec import *
import os,gzip,signal
def timeout(*args):raise TimeoutError
signal.signal(signal.SIGALRM,timeout)
def write(key):
    rows=[];idx={}
    def add(k):
        if k in idx:return idx[k]
        m,l,ls=k
        if m==7:row=[l,cert[k]]
        else:
            a,b,p=cert[k]
            row=[add(a),add(b),p]
        i=len(rows);idx[k]=i;rows.append(row)
        return i
    add(key)
    return rows
def gen(m,l,w,tl):
    fn=f'bank/{w}_{m}_{l}.gz'
    if os.path.isfile(fn):return True
    cert.clear()
    signal.alarm(tl)
    try:
        key=trygoal(m,l,w,4)
        if key is None:return False
        rows=write(key)
    except TimeoutError:return False
    finally:signal.alarm(0)
    with gzip.open(fn,'wt',compresslevel=3) as f:json.dump(rows,f,separators=(',',':'))
    return True
if __name__=='__main__':
    a0,b0,d0=map(int,sys.argv[1:])
    random.seed(a0)
    for c in range(a0,b0,d0):
        start=time.time()
        res=[]
        for m in range(7,15):
            if m<=c-2 and goal(m,1,c+m) and gen(m,1,c+m,5):res.append(m)
            if len(res)>=3 and m>=10:break
        band=next((m for m in range(7,15) if goal(m,-1,c) and gen(m,-1,c,5)),None)
        print(c,res,band,round(time.time()-start,2),flush=True)
