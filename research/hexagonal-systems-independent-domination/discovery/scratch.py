from trans import *
@cache
def run(p,d):
    q,g,i=go(p,d)
    return q,i-g
def dist(n):
    b=0
    t={(p0,''):(0,'')}
    for l in range(1,n+1):
        t2={}
        for (p,v),(a,w) in t.items():
            for d in [0,1,2]:
                q,diff=run(p,d)
                x='ASR'[d]+v
                if x in ('RASSRA','ARSSRA','ARSSAR','RASSAR'):continue
                k=(q,x[:5])
                t2[k]=max(t2.get(k,(-1,'')),(a+diff,'ASR'[d]+w))
        t=t2
        if l%3==0 or max(t.values())[0]>b:print(l,max(t.values()))
        b=max(t.values())[0]
b=0
if __name__=='__main__':dist(50)
