import sympy as sp
z,u,t=sp.symbols('z u t')
exec(open('referee_poly.py').read().split("def cp(A):")[0].split("F={")[0]); 
src=open('referee_poly.py').read(); exec("def cp(A):"+src.split("def cp(A):")[1].split("for v in (34")[0])
v=42; rows=[l.split() for l in open('bip42-min-c8.txt')]; assert len(rows)==13
C=[]
for w in rows:
    if w[1]!='56': continue
    adj=[[] for _ in range(v)]
    for e in w[3:]:
        a,b=map(int,e.split('-'));adj[a].append(b);adj[b].append(a)
    tr=[0]*21
    for i in range(v):
        x=[int(i==j) for j in range(v)]
        for k in range(21):
            x=[sum(x[a] for a in n) for n in adj]; tr[k]+=sum(a*a for a in x)
    C.append((tr,int(w[2]),adj,w))
C.sort(key=lambda c:c[0])
for c in C: print('tr8',c[0][3],'tr10',c[0][4],'tr12',c[0][5],'aut',c[1])
print('unique',C[0][0]!=C[1][0])
adj=C[0][2]; A=[[int(j in adj[i]) for j in range(v)] for i in range(v)]
P=sp.Poly(cp(A),z); q,r=sp.div(P,sp.Poly(z**2-9,z)); assert r.is_zero
Q=sum(c*u**(m[0]//2) for m,c in q.terms()); print('Q42 =',sp.factor(Q)); print('edges',' '.join(C[0][3][3:]))
# complement
col={0:0};s=[0]
for x in s:
    for y in adj[x]:
        if y not in col: col[y]=1-col[x];s.append(y)
D=sp.Poly(cp([[int(col[i]!=col[j] and not A[i][j]) for j in range(v)] for i in range(v)]),z)
assert D==sp.Poly(z**2-18**2,z)*q
p=21;x=p*t+18
assert sp.Poly(4*(t+1)*D.as_expr().subs(z,x)**2,t)==sp.Poly(4*p**2*(t+1)*(p*t+36)**2*Q.subs(u,x**2)**2,t)*sp.Poly(t**2,t); print('(83,73) formula ok')
# known graphs: GH(2), S(70,3)
for v,Q in ((70,(u-1)**4*(u-6)*(u-2)*(u**2-6*u+2)**5*(u**2-6*u+3)**4*(u**2-6*u+6)**5),(126,u**14*(u-2)**27*(u-6)**21)):
    R=sp.Poly(sp.expand(Q*(u-9)),u); c=R.all_coeffs(); assert R.degree()==v//2 and -c[1]==3*v//2 and c[1]**2-2*c[2]==15*v//2; print(v,'traces 2,4 ok')
