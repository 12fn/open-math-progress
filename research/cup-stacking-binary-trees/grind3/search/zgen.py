from batch import *
def build(c,l,m):
    w=c+m
    cut=l>=m+1
    fn=f'bank/{w}_{m}_{l}.gz'
    if os.path.isfile(fn):return True
    for _ in range(3):
        cert.clear()
        ls=goal(m,l,w)
        if not ls:return False
        if cut:
            b,j=ls[0]
            if b<=l:continue
            key=m,0,tuple(sorted(((b-l,j),)+ls[1:]))
        else:key=m,l,ls
        if not find(key,4):continue
        rows=write(key)
        if cut:rows.append(['tail',l,b-l,j])
        with gzip.open(fn,'wt',compresslevel=3) as f:json.dump(rows,f,separators=(',',':'))
        return True
def run(c,l):
    for m in range(7,16):
        signal.alarm(10)
        try:
            if build(c,l,m):return m
        except TimeoutError:pass
        finally:signal.alarm(0)
if __name__=='__main__':
    c,k,d=map(int,sys.argv[1:])
    random.seed(k)
    for l in range(k,c,d):print(c,l,run(c,l),flush=True)
