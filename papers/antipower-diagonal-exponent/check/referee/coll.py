# The collision bound in the proof of Lemma 10, on real blocks: simulation, exact product and bound exp(-cm(m-1)/2p).
import random,math
random.seed(3)
def seq(a,p,ph,n):return ''.join('1' if ((ph+i)%p)%a==0 or (ph+i)%p==p-1 else '0' for i in range(n))
for a,h,E,b,m in ((8,0,10,5,2),(8,1,12,20,3),(16,1,10,37,5),(16,1,12,1,2),(10,2,10,100,6),(32,1,8,200,14),(6,2,12,300,8)):
    p=a*4**h;Ln=E*p;gap=17;hits=0;N=6000;off=random.randrange(b)
    # tiles spaced irregularly; block grid fixed
    st=[];x=off
    for i in range(m):st.append(x);x+=Ln+random.randrange(gap*b+1)
    sel=[]
    c=min(((y+Ln)//b)-(-(-(y+7)//b)) for y in st); c=min(c,p//(2*m)+1)
    for y in st:
        i0=-(-(y+7)//b);sel.append([(i0+i)*b-(y+7) for i in range(c)])
    intr=any(len({o%p for o in s})<c for s in sel)
    phase_eq_iff=True
    for t in range(N):
        B=[];Q=[]
        for s in sel:
            ph=random.randrange(p);z=seq(a,p,ph,Ln-7)
            for o in s:B.append(z[o:o+b]);Q.append((ph+o)%p)
        hits+=len(set(B))==len(B)
        if t<200:
            for i in range(len(B)):
                for j in range(i):
                    if Q[i]==Q[j]: assert B[i]==B[j]
                    elif B[i]==B[j]: phase_eq_iff=False
    pr=math.prod(max(0,1-i*c/p) for i in range(m))
    print(f'a={a} p={p} b={b} m={m} c={c} internal dup={intr} simulated P(all distinct)={hits/N:.4f} product={pr:.4f} bound={math.exp(-c*m*(m-1)/2/p):.4f} equal blocks only at equal phase={phase_eq_iff}')
