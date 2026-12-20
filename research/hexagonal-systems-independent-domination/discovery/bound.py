from machine import *
bad=['ARSSAR','ARSSRA','RASSRA','RASSAR']
def calc(n):
    prefs={w[:j] for w in bad for j in range(6)}
    todo={('00',''):0}
    def edges(p,v):
        for x,(q,d) in zip('SAR',pair(p)):
            if n==8 and v+x in bad:continue
            u=max((z for z in prefs if (v+x).endswith(z)),key=len) if n==8 else ''
            yield x,(q,u),1-n*d
    for l in range(50):
        t=todo.copy()
        for s,a in todo.items():
            for x,q,c in edges(*s):
                t[q]=min(t.get(q,999),a+c)
        if todo==t:break
        todo=t
    z={p:min(a for (q,v),a in todo.items() if p==q) for p in connected()}
    for p in z:
        for x,(q,d) in zip('SAR',pair(p)):
            if z[q]>z[p]+1-n*d: print('exception',p,x,q,d,z[p],z[q])
    return z
if __name__=='__main__':
 a,b=map(calc,[7,8])
 for p in a:
    if p<=p.translate(str.maketrans("ABLR","BARL")):print(p,a[p],b[p])
