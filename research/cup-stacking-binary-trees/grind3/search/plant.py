from supplies import *
import sys,json,gzip
def get(x,c,levels):
    for L in levels:
        if x==2 and not cap(L,0):continue
        if x==1 and not (upper(L,1) and upper(L,-1)):continue
        for m in (11,10,9,12):
            r=test(c+L if x==1 else c,L,m,x,cap if x==2 else upper)
            if r:return [x,c]+r

def bands():
    for w in range(386,65536):
        if w<=800 and str(w) in miss[0]:continue
        ans=get(0,w,range(21,35) if w<=3000 else [34,35,36,37,38,39,40])
        if ans:yield ans
        else:print('band',w,flush=True)
def xs():
    for c in range(267,32770):
        if c<=800 and str(c) in miss[1]:continue
        ways=[range(21,35)] if c<3000 else [range(i,49,4) for i in (36,37,38,39)]
        for ll in ways:
            ans=get(1,c,ll)
            if ans:yield ans
            else:print('X',c,ll,flush=True)
def sevens():
    for w in range(304,4001):
        ans=get(2,w,[21,25,26,27,37])
        if ans:yield ans
def save(part,ans):
    with gzip.open(part+'.gz','wt') as f:json.dump(list(ans),f,separators=(',',':'))
if __name__=='__main__':
    miss=[set(open(Path(__file__).with_name('miss'+str(i))).read().splitlines()) for i in (0,1)]
    for part in sys.argv[1:]:
        save(part,globals()[part]())
