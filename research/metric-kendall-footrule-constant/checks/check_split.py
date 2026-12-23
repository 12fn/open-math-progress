# Exact rational check of the inequality in six variables, proof.md, section 6. Reads a list of cuts (see propose_split.cpp) from stdin and trusts nothing in it:
# it rebuilds each box, checks that every leaf is infeasible or has a proved upper bound <= target, and that the tree is complete. No rounding anywhere.
# usage: propose_split 415 575 5060 2000000000 part | check_split.py 415 575 5060 part    (part 0..7 is the slab part/8 <= b <= (part+1)/8; all eight are needed)
# Variables (a=max(a,b)=1): b, al=1/X, y=1/(1+Y), ze=1/Z in [0,1], q, r in [0,8]. A value 8 of q or r stands for every value >= 8, where that side's charge is 0 since 8 >= 1/p+1.
# Domain: ze<=y, q<=Y, r<=X-1+(1-b)y, and q>=Y/X when q<8.
import sys
from gmpy2 import mpq as Q
p,l,T=(Q(int(s),1000) for s in sys.argv[1:4]);part=int(sys.argv[4]);one=Q(1);nil=Q(0);E=Q(8);f=1-l
assert 0<p<1 and 0<l<1 and 1/p+1<=8 and 0<=part<8
def peak(al,e): # exact max over 0<=w<=al of w(e+p al-p w), clipped at 0; convex and nondecreasing in e
    s=e+p*al
    if s<=0:return nil
    w=s/(2*p)
    return al*e if w>=al else s*w/2
def side(al,q0,q1,n,g,c0,rate): # bound of (1+p al-pq)^+(1+n q/(f+l g t(q)))+n/(f+l g c0) peak(al,1-pq) for q0<=q<=q1, where t(q)>=max(c0,min(1,rate q)); rate None means t=1
    c=1+p*al
    if c<=p*q0:return nil
    t=lambda q:one if rate is None else max(c0,min(one,rate*q))
    k=n/(f+l*g*c0);P0=k*peak(al,1-p*q0)
    # first bound: q/(f+l g t(q)) is at most its value at q1 with t(q1), since q/(A+B max(c0,min(1,rate q))) is nondecreasing in q
    u=(c-p*q0)*(1+n*q1/(f+l*g*t(q1)))+P0
    # second bound: freeze the slope m at q0 (it is nonincreasing in q) and replace the convex peak by its chord; above q=c/p everything is 0
    q2=min(q1,c/p)
    if q2>q0:
        m=n/(f+l*g*t(q0));s=(k*peak(al,1-p*q2)-P0)/(q2-q0);C=p*m;B=c*m-p+s
        w=min(q2,max(q0,B/(2*C)));u=min(u,c+P0-s*q0+(B-C*w)*w)
    return u
def verdict(box): # None if no feasible point, else an upper bound over the box
    (b0,b1),(a0,a1),(y0,y1),(z0,z1),(q0,q1),(r0,r1)=box
    y1=min(y1,1/(1+q0))                           # q<=(1-y)/y  <=>  y<=1/(1+q)
    if q1<8 and a0>0:y0=max(y0,a0/(a0+q1))        # Y<=qX<=q1/a0
    z1=min(z1,y1);y0=max(y0,z0)
    if y0>y1 or z0>z1:return None
    a1=min(a1,1/max(one,1+r0-(1-b0)*y1))          # 1/al >= 1+r-(1-b)y
    if a0>a1:return None
    # G=(1+b^2(y-z)+(1-y)t^2)/2 with t=max(b,1-delta), delta=1/al-Y/q; increasing in b and t, decreasing in y (t>=b) and z.
    # For q=8 (standing for larger values) the charge of this side is 0, so the formula with q1=8 only has to cover true values q<=8.
    t=b0
    if a0>0 and q1>0:t=max(t,1-1/a0+(1/y1-1)/q1)
    if t>1:t=one
    g=(1+b0*b0*(y1-z1)+(1-y1)*t*t)/2
    e1=side(a1,q0,q1,1-l*b0*z0,g,a0,None if y0==1 else y0/(1-y0))      # q/Y >= max(1/X, q y/(1-y))
    d=1-b0*a0
    e2=side(b1*z1,r0,r1,1-l*a0,1-a1/2,z0,None if d==0 else a0/d)       # r/|W| >= max(1/Z, r/(X-b))
    return 1+e1+e2
if __name__=='__main__':
    st=[((Q(part,8),Q(part+1,8)),)+((nil,one),)*3+((nil,E),)*2];n=leaf=inf=0;top=nil;rd=sys.stdin.buffer
    while st:
        buf=rd.read(1<<20);assert buf,'tree ends early'
        for k in buf:
            assert st,'tree has extra bytes';box=st.pop();n+=1
            if k<6:
                lo,hi=box[k];m=(lo+hi)/2;st.append(box[:k]+((lo,m),)+box[k+1:]);st.append(box[:k]+((m,hi),)+box[k+1:]);continue
            u=verdict(box)
            if k==7:assert u is None,('not infeasible',box);inf+=1
            else:
                assert k==6;leaf+=1
                if u is not None:
                    assert u<=T,('bound too large',box,u)
                    if u>top:top=u
    assert not rd.read(1)
    print('EXACT CHECK PASSED part',part,': p',p,'lambda',l,'target',T,'boxes',n,'leaves',leaf,'infeasible',inf,'largest leaf bound',float(top),flush=True)
