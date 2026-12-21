# Independent check of the weight-function upper bound (Sec. 1) and shift obstruction.
def U_of(v): return (5*v+19)//18
def wfun(v,K):
    t=v//18; H=(v-1)//2; M=H-2*t; B=4*M-2*t; C=B-6*t
    assert C>0 and t<K<=M and 3*K<=v
    def w(i):  # scaled by 2 to keep integer C/2
        return 2*max(-C,6*i-B) if i<K else max(C,2*(2*B-6*i))
    return w,H
bad=[]
for v in range(37,2400):
    if v%6 not in (1,3): continue
    t,r=divmod(v,18); U=U_of(v)
    for K in (U,U+1):
        w,H=wfun(v,K)
        S=sum(w(i) for i in range(1,H+1))
        if K==U+1 and S>=0: bad.append(('S>=0',v))
        # nonnegativity for every K-good triple: gaps a<=b<=c, a+b+c=v, a+b>=K
        if v<=400:
            for a in range(1,v//3+1):
                for b in range(a,(v-a)//2+1):
                    c=v-a-b
                    if c<b or a+b<K: continue
                    d=min(c,a+b)
                    if w(a)+w(b)+w(d)<0: bad.append(('neg',v,K,a,b,c))
        if K==U and r in (9,15):
            q=v//3; S2=S//2
            exp={9:10*t+8,15:4*t+8}[r]
            if 2*S!=2*2*exp and S!=2*exp: bad.append(('S@U',v,S2,exp))
            if S-w(q)>=0: bad.append(('obstr',v))
            if (S-w(q))!=2*({9:-6*t-6,15:-12*t-18}[r]): bad.append(('obstrval',v,(S-w(q))/2))
print('issues',bad[:10],len(bad))
