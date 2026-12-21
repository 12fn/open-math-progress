from itertools import combinations_with_replacement as comb
from search import solve,pretty
def generate(r,h,w,minimum):
    v=36*1000+18*h+r
    q=v//3 if v%3==0 else None
    L=w+1
    R=9*h+r//2-2*w
    if R+2<2*L: return
    for f in comb(range(L,R+3),8):
        if 2*f[0]>R+2:break
        a,b,c,d=f[0]+f[6],f[2]+f[4],f[1]+f[7],f[3]+f[5]
        if (a-b)%2==0 or (c-d)%2==0 or max(c,d)>R+2:continue
        if min(a,b)<max(f[7],5*h+minimum):continue
        if (c-a)%2 and (c<b or d<a): continue
        es=[]
        for i in range(L,R+1):
            l=2+sum(i>=x for x in f)
            if l==10:l+=2*sum(i>=x and (i-x)%2==0 for x in (a,b,c,d))
            es.append(l*1000+i)
        if q:
            if q not in es:continue
            es.remove(q)
        yield f,es
def find(r,par,minimum,lim=5):
    for m in range(lim+1):
        for h in range(par,8,2):
            w=3*h+r//6-m
            if 9*h+r//2-2*w+2 < 2*w+2:continue
            v=36*1000+18*h+r
            for f,es in generate(r,h,w,minimum):
                opts=[]
                for i,x in enumerate(es):
                    for y in es[i+1:]:
                        if x+y<10000+5*h+minimum:continue
                        z=min(x+y,v-x-y)
                        if y<z and z in es:opts.append((x,y,z))
                ans=solve([],es,opts,200)
                if ans is not None:return h,w,f,ans
if __name__=='__main__':
 import sys
 for r in [1,3,9,13,15]:
    for par in [0,1]:
        res=find(r,par,int(sys.argv[1]),int(sys.argv[2]))
        if res:
            h,w,f,ans=res
            print(r,par,h,w,f,pretty(ans),flush=True)
        else:print(r,par,'fail',flush=True)
