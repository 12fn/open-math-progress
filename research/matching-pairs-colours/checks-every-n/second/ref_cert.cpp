// Second, separately written certification of the computations in shoes-every-n.md. Shares no code with the programs one folder up.
// Interval class: ordinary rounding to nearest, every result moved outward by one unit in the last place. libm exp is widened by 4e-16 relative.
// usage: ref_cert L n1 n2 | Z m1 m2 | S n1 n2 | S0 n0 bmin | one | U | M      (see main)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <functional>
#include <map>
#include <string>
#include <limits>
using namespace std; typedef double R; const R INF=numeric_limits<R>::infinity();
inline R up(R a){ return a+fabs(a)*2.3e-16+1e-320; } inline R dn(R a){ return a-fabs(a)*2.3e-16-1e-320; }
struct J{ R a,b; J(R x=0):a(x),b(x){} J(R x,R y):a(x),b(y){} };
inline J operator+(J x,J y){return J(dn(x.a+y.a),up(x.b+y.b));} inline J operator-(J x,J y){return J(dn(x.a-y.b),up(x.b-y.a));}
inline J operator*(J x,J y){ if(x.a>=0&&y.a>=0) return J(max(0.0,dn(x.a*y.a)),up(x.b*y.b)); R p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b; return J(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
inline J operator/(J x,J y){ if(!(y.a>0)){puts("division by an interval that is not positive");exit(3);} R p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b; return J(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
inline J cl(J x,R lo=0,R hi=INF){ return J(min(max(x.a,lo),hi),max(min(x.b,hi),lo)); }           // the true value is known to lie in [lo,hi]
inline J Ex(J x){ return J(max(0.0,exp(x.a)*(1-4e-16)),exp(x.b)*(1+4e-16)+1e-320); }
inline J Sq(J x){ R p=x.a*x.a,q=x.b*x.b; if(x.a<=0&&x.b>=0) return J(0,up(max(p,q))); return J(max(0.0,dn(min(p,q))),up(max(p,q))); }
inline J Rt(J x){ return J(max(0.0,dn(sqrt(max(x.a,0.0)))),up(sqrt(max(x.b,0.0)))); }
inline J P(J x,int k){ J r(1); for(;k;k>>=1){ if(k&1) r=r*x; if(k>1) x=x*x; } return r; }                         // x>=0
int fails=0; void say(bool ok,const char*s){ if(!ok){fails++;} printf("%s %s\n",ok?"OK  ":"FAIL",s); fflush(stdout);}
// ---------- one special colour -------------
J Xq(J x,J beta){ J s=Sq(x/(J(1)-x)); return s/(s+beta); }
R Ylower(R x,R beta){ // sum over k of x q^k (T-terms) in the unsummed form x * sum_{i<=k} u^i a^{k-i} twice: here via differences a^(k+1)-u^(k+1) and a^k-u^k
  J X(x),q=J(1)-X,b=cl(J(1)-J(beta)),B(1),Q=X*X; R s=0; int K=(int)(28/x)+2; for(int k=0;k<K&&Q.b>1e-16;k++){ J u=q*B,a=X+u; J ak=P(cl(a,0,1),k),uk=P(u,k); // [a^{k+1}-u^{k+1}]/(a-u) + [a^k-u^k]/(a-u)
    J t=(a*ak-u*uk+ak-uk)/X; t.a=max(t.a,0.0); s=dn(s+(Q*t).a); Q=Q*q; B=B*b; } return s; }
// D(p(n,x)) from the left-hand words: c_j(i)= chance that j left draws show i ordinary colours and at least one special; right draws avoid them
R Dlow(int n,R x){ J X(x),q=J(1)-X,u=q/J(n); int K=(int)(36/x)+3,I=min(n,K+1); vector<J> c(I+2),e(I+2),A(I+2,J(1)),av(I+2),st(I+2),nw(I+2); for(int i=0;i<=I;i++){ st[i]=u*J(i); av[i]=u*J(n-i); if(i==n) av[i]=J(0);} e[0]=J(1); R S=0; J lost(0);
  // Y_0 = x sum_k ( sum_i c_{k+1}(i) av_i^k + sum_i c_k(i) av_i^k )
  for(int k=0;k<K;k++){ int m=min(k,I); J t(0); if(k>0) for(int i=0;i<=m;i++) t=t+c[i]*A[i];
    for(int i=min(k+1,I);i>=0;i--){ J ne=e[i]*st[i],nc=c[i]*(X+st[i])+X*e[i]; if(i>0){ne=ne+e[i-1]*av[i-1];nc=nc+c[i-1]*av[i-1];} e[i]=ne;c[i]=nc; }
    for(int i=0;i<=min(k+1,I);i++) t=t+c[i]*A[i]; S=up(S+t.b); for(int i=0;i<=I;i++) if(A[i].b>0) A[i]=(A[i].b<1e-30)?J(0,A[i].b):A[i]*av[i]; }
  // tail: T_{k+1,k}+T_{kk} <= 2 q^k
  J tail=J(2)*P(q,K)/X; return (Xq(X,J(1)/J(n))-X*(J(0,S)+tail)).a; }
R bestx(int n){ R r=1/sqrt((R)n); auto f=[&](R c){ R x=c*r/(1+c*r); return Xq(J(x),J(1)/J(n)).a-Ylower(x,1.0/n); }; R b=0,bc=1; for(R c=1;c<3;c+=.01){R v=f(c); if(v>b){b=v;bc=c;}} return bc*r/(1+bc*r); }
// Off [xl,xr] the bound X-Y is < d at beta=1/n2. For fixed c it falls as beta grows (partM), so for beta in [1/n2,bs] x/q lies in [zl,zr*sqrt(beta n2)].
// xr: right end for all beta<=bs;  x1: right end at beta=1/n2;  xz: right end for beta<=1/n1
// tab: slabs of c with the largest admissible beta. top(xa,xb) = largest admissible beta for x in [xa,xb], 0 if none.
struct Slab{ R u,v,b; };
struct W{ R d,xl,xr,bs,x1,xz; int n2; vector<Slab> tab; R top(R xa,R xb)const{ if(xb>=1) return bs; J l=J(xa)/(J(1)-J(xa)),h=J(xb)/(J(1)-J(xb)); R r=0; for(const Slab&t:tab){ J bl=Sq(l/J(t.v)),bh=Sq(h/J(t.u)); if(bl.a>t.b||bh.b<1.0/n2*(1-1e-13)) continue; r=max(r,min(t.b,bh.b)); } return r; } };
R Xc0(R c){ J a=Sq(J(c)); return up(1-(J(1)/(J(1)+a)).a); }
inline R widen(R x,R f){ if(x>=1) return 1; J z=J(x)/(J(1)-J(x))*Rt(J(f)); return min(1.0,(z/(J(1)+z)).b); } // window for beta>=1/n2, and largest beta
W window(int n1,int n2,R wid){ W w; R x0=bestx(n1); w.d=Dlow(n1,x0); if(n1<40) for(R z=.94;z<1.08;z+=.01) w.d=max(w.d,Dlow(n1,x0*z)); w.xl=1;w.xr=0; R beta=dn(1.0/n2);
  function<void(R,R)> go=[&](R a,R b){ if(b<1&&Xq(J(b),J(beta)).b<w.d) return; if(a>0){ R t=(b<1?Xq(J(b),J(beta)).b:1.0); if(up(t-Ylower(a,beta))<w.d) return; } if(b-a<wid*x0){ w.xl=min(w.xl,a);w.xr=max(w.xr,b);return;} R m=(a+b)/2; go(a,m);go(m,b); };
  go(0,1); if(w.xr<=w.xl){puts("empty window");exit(4);}
  // Largest beta for each slope c=x/(q sqrt beta): by the monotonicity (mode M) the set {X-Y>=d} is, for each c, an interval of beta starting at 1/n2 or below.
  // tab[i] belongs to c in [e_i,e_(i+1)]; bisection on log(beta) keeps the last beta at which every c of the slab is excluded.
  w.x1=w.xr; w.xz=widen(w.x1,up((R)n2/n1)); R q2=sqrt((R)n2); R ca=dn(w.xl/(1-w.xl)*q2*(1-1e-13)),cb=w.x1>=1?7.5:w.x1/(1-w.x1)*q2*(1+1e-13); ca=max(ca,.2); const int m0=45;
  function<bool(R,R,R)> out=[&](R u,R v,R b)->bool{ J z=J(u)*Rt(J(b)); R x=(z/(J(1)+z)).a; if(up(Xc0(v)-Ylower(x,b))<w.d) return true; if(v-u<1e-6) return false; R m=(u+v)/2; return out(m,v,b)&&out(u,m,b); };
  w.bs=0; w.xr=0; for(int k=0;k<m0;k++){ R u=ca+(cb-ca)*k/m0,v=k+1==m0?cb:ca+(cb-ca)*(k+1)/m0; R g=log(1+.45/sqrt((R)n1)),bad=0,good=g; auto at=[&](R y){return min(1.0,up(exp(y)/n1*(1+1e-13)));}; while(at(good)<1&&!out(u,v,at(good))){bad=good;good*=2;}
    for(int r=0;r<5;r++){ R m=(bad+good)/2; if(at(m)<1&&out(u,v,at(m))) good=m; else bad=m; } w.tab.push_back({u,v,at(good)}); w.bs=max(w.bs,at(good)); J z=J(v)*Rt(J(at(good))); w.xr=max(w.xr,min(1.0,(z/(J(1)+z)).b)); }
  w.n2=n2;
  return w; }
// ---------- pair convexity ----------
R ratio(int n,J x,J s,R beta){ // upper bound of Y_ww s2^3/(8 x^2); s = sigma/q - 2/n
  J q=J(1)-x,h=J(2)/J(n); int N=n-2; J sg=cl(q*(h+s)),g=cl(q*(J(N)/J(n)-s)); J v=J(beta)-J(1)/J(n); R nu=1,bl=0,bu=0; J A1=cl(J(1)-sg,0,1); if(N==0){sg=q;g=J(0);A1=x;}
  else { if(!(g.a>0)) return INF; J vv=v-Sq(s)*(J(.5)+J(1)/J(N)); if(vv.b<0) return 0; J V=J(0,vv.b)*Sq(q/g); R Vu=V.b; J iN=J(1)/J(N); J e=(iN*iN+J(3)*iN*J(Vu)+J(Vu)*Rt(J(Vu)))/(iN+J(Vu)); nu=min(1.0,e.b); bl=iN.a; bu=min(1.0,up(iN.b+Vu)); if(N==1){nu=bl=bu=1;} }
  R wu=(Sq(J(sg.b))/J(4)).b, su=sg.b; int K=(int)(44/x.a)+4; int M=n<16?K+1:n<40?48:n<100?34:24; M=min(M,K+1); if(M<K+1&&!(q.b+su<1)) return INF;
  // omega(a',b') table on demand by rows
  vector<R> gpow(K+2),occ(K+2),lowm(K+2); { J p(1); J o(1),c(1); J nq=cl(J(1)-J(nu)),cq=cl(J(1)-J(bu)); for(int b=0;b<=K+1;b++){ gpow[b]=p.b; occ[b]=((J(1)-o)/J(nu)).a; lowm[b]=(g*c).a; p=p*J(g.b); o=o*nq; c=c*cq; } }
  vector<R> Ap(K+3),oa(K+3); { J p(1); for(int a=0;a<=K+2;a++){ Ap[a]=p.b; oa[a]=N?((J(1)-Ex(J(0)-J(a)*J(nu)*g/J(A1.b)))/J(nu)).a:0; p=p*J(A1.b);} }
  auto om=[&](int a,int b)->R{ if(a<=0) return 0; if(N==0) return b?0:Ap[a]; R e=b?Ex(J(0)-J(bl)*J(max(occ[b],0.0))*J(max(oa[a],0.0))).b:1; R lo=max(0.0,P(J(max(0.0,lowm[b])),a).a); return max(0.0,(J(gpow[b])*(J(Ap[a])*J(e)-J(lo))).b); };
  // second derivative table: u^a v^b+u^b v^a with m=min, i=|a-b|
  vector<R> sp(2*M+5),wp(M+2); { J p(1),z(1); for(int i=0;i<2*M+5;i++){sp[i]=p.b;p=p*J(su);} for(int i=0;i<=M+1;i++){wp[i]=z.b;z=z*J(wu);} }
  auto d2=[&](int a,int b)->R{ int m=min(a,b),i=abs(a-b); R r=0; if(m>=2) r=up(up((R)m*(m-1)*wp[m-2])*sp[i]); if(i==0) r*=2; if(i>=4&&!(m==1&&i<=6)) r=up(r+up(up((R)i*(i-3)*wp[m])*sp[i-4])); return r; };
  vector<vector<R>> dd(M+1,vector<R>(M+1)); for(int a=1;a<=M;a++)for(int b=1;b<=M;b++) dd[a][b]=d2(a,b);
  R tot=0; vector<R> bin(M+2,0.0),bi1(M+2,0.0); bin[0]=1; // Pascal rows
  for(int k=0;k<=K;k++){ // bin=row k ; bi1=row k+1
    for(int a=0;a<=M;a++) bi1[a]=a?up(bin[a]+bin[a-1]):1; R row=0;
    for(int b=1;b<=min(M,k);b++){ R r=0; for(int a=1;a<=min(M,k+1);a++){ R z=dd[a][b]; if(z==0) continue; r=up(r+up(z*up(up(bi1[a]*om(k+1-a,k-b))+(a<k?up(bin[a]*om(k-a,k-b)):0)))); } row=up(row+up(bin[b]*r)); }
    tot=up(tot+row); if(M<K+1){ J c=J(2.2)*P(J(k+1),4)*P(J(1)+J(su),k+1)*P(J(q.b)+J(su),max(k-4,0))*J(ldexp(1.0,2-M)); tot=up(tot+c.b); } for(int a=0;a<=M;a++) bin[a]=bi1[a]; }
  J r=P(J(K+3)/J(K+2),4)*J(q.b); if(r.b>=1) return INF; tot=up(tot+(J(3)*P(J(K+2),4)*P(J(q.b),K-3)/(J(1)-r)).b);
  J s2=Sq(x)+Sq(q)*J(beta); return (J(tot)*P(J(s2.b),3)/(J(8)*x)).b; }
// Lemma L for one range of c and all eps<=e0, by a lattice/integral comparison
R lemL(R c0,R c1,R b0){ const R st=1.0/64; R worst=0; int nc=max(1,(int)ceil((c1-c0)/.006)); for(int i=0;i<nc;i++){ J c(dn(c0+(c1-c0)*i/nc),up(c0+(c1-c0)*(i+1)/nc)); for(int l=0;l<120;l++){ R ra=l/120.0,rb=(l+1)/120.0; R S=0; J rr=cl(J(1)-Sq(J(ra,rb)),0,1);
      auto H=[&](R t0,R t1){ J s=J(t1)+J(6*b0); J hh=cl((J(1)-Ex(J(-rb)*J(t0)))/J(rb)); J ee=Ex(J(0)-(J(c.a)+J(ra))*J(t0)-J(rr.a)*Sq(J(hh.a))); return (P(s,3)*ee*(J(4)*s*(c+J(1.4142136)*J(rb)+J(2)*s*rr)+J(6))).b; };
      for(R t=0;t<45;t+=st) S+=H(t,t+st)*(st+b0)*(1+1e-14); S+=5*b0*H(0,0)*(1+1e-14)+1e-7; J z=J(S)*J(b0)*P(J(1)+Sq(c),3)/(J(24)*c); worst=max(worst,z.b*(1+1e-10)); } } return worst; }
void partL(int n1,int n2){ R worst=0; bool all=true; for(int n=n1;n<=n2;){ int m=n<=1150?n:min(n2,(int)(n*1.004)); W w=window(n,m,n<100?.003:.01); bool ok=true; R wr=0; if(n>1150){ R rn=sqrt(w.bs); R c0=w.tab.front().u,c1=w.tab.back().v; wr=lemL(c0,c1,up(rn)); ok=wr<1; }
    else { R sm=n==2?0:sqrt(2*(n-2.0)/n*(w.bs-1.0/n)*1.0000001)+1e-12; struct Q{R a,b,c,d;}; vector<Q> q{{w.xl,w.xr,-sm,sm}}; int cnt=0; while(!q.empty()){ Q z=q.back();q.pop_back(); if(++cnt>3000){ok=false;break;} R bt=w.top(z.a,z.b); if(bt==0) continue; R r=ratio(n,J(z.a,z.b),J(z.c,z.d),max(bt,up(1.0/n))); if(r<1){wr=max(wr,r);continue;} if(n==2||(z.b-z.a)/(w.xr-w.xl)*1.5>(z.d-z.c)/(2*sm)){R t=(z.a+z.b)/2;q.push_back({z.a,t,z.c,z.d});q.push_back({t,z.b,z.c,z.d});}else{R t=(z.c+z.d)/2;q.push_back({z.a,z.b,z.c,t});q.push_back({z.a,z.b,t,z.d});} } }
    if(!ok) printf("fail n=%d..%d ratio %g\n",n,m,wr); all=all&&ok; worst=max(worst,wr); n=m+1; } char s[200]; sprintf(s,"pair convexity n=%d..%d worst ratio %.4f",n1,n2,worst); say(all,s); }
// ---------- scale derivative ----------
R Zl(int m,J x){ J q=J(1)-x; int K=(int)(42/x.a)+3; int I=min(m,K); vector<J> p(I+3,J(0)),L(I+3),Rr(I+3),a(I+3),b(I+3),c1(I+3),c2(I+3),s1(I+3),s2(I+3); J u=q/J(m);
  for(int i=0;i<=I+2;i++){ int j=min(i,m); J w=q*(J(j)/J(m)),v=q*(J(m-j)/J(m)); a[i]=J(1)-w;b[i]=v;L[i]=Rr[i]=J(1); J wn=q*(J(j+1)/J(m)); J vu=v*u; c1[i]=w*(x-w)-vu; c2[i]=w*(x+w)+vu; s1[i]=v*wn; s2[i]=v*(x+wn); }
  p[0]=J(1); J Q(1); R S=0; int lo=0; J lost(0); for(int k=0;k<K;k++){ int hi=min(k,I); J t=lost*J(-9,9); for(int i=lo;i<=hi;i++){ J ph; if(i==m) ph=L[i]*c1[i]+Rr[i]*c2[i]; else ph=L[i]*c1[i]+Rr[i]*c2[i]+s1[i]*(L[i]-L[i+1])-s2[i]*(Rr[i]-Rr[i+1]); if(i==m&&k==0) ph=J(-9,9); t=t+p[i]*ph; }
    S=dn(S+(J(k+1)*Q*t).a); for(int i=min(hi+1,I);i>=lo;i--){ J z=p[i]*(J(i)/J(m)); if(i>lo) z=z+p[i-1]*(J(m-i+1)/J(m)); p[i]=z; } while(lo<min(k+1,I)&&p[lo].b<1e-16){lost=lost+p[lo];p[lo]=J(0);lo++;} for(int i=lo;i<=I+2;i++){L[i]=L[i]*a[i];Rr[i]=Rr[i]*b[i];} Q=Q*q; }
  J tail=J(-9,9)*Q*(J(K+1)/x+J(1)/(x*x)); return (x*(J(S)+tail)).a; }
void partZ(int m1,int m2){ bool all=true; R worst=INF; long boxes=0; for(int m=m1;m<=m2;){ int e=m<300?m:min(m2,(int)(m*1.01)); W w=window(m,e,.01); 
    for(int n=m;n<=e;n++){ vector<pair<R,R>> q; int k0=n<30?2:4; for(int i=0;i<k0;i++) q.push_back({w.xl+(w.xz-w.xl)*i/k0,w.xl+(w.xz-w.xl)*(i+1)/k0}); int c=0; while(!q.empty()){ auto z=q.back();q.pop_back(); boxes++; if(++c>20000){all=false;printf("fail Z %d\n",n);break;} R r=Zl(n,J(z.first,z.second)); if(r>0){worst=min(worst,r*sqrt((R)n));continue;} R t=(z.first+z.second)/2;q.push_back({z.first,t});q.push_back({t,z.second}); } }
    m=e+1; } char s[200]; sprintf(s,"scale derivative m=%d..%d, min lower bound*sqrt(m) %.4f, boxes %ld",m1,m2,worst,boxes); say(all,s); }
// ---------- two or more colours in S ----------
// average of the absence chance of an ordinary colour (weights p_j/g) given that the large colour is present among k draws, lower bound
inline J absent(J q,J g,R B,int k,J crude){ J y=J(min((J(B)/J(g.a)).b,g.b)); /* B<=g^2 always */ J num=P(cl(q-y),k)-P(cl(g-y),k),den=P(q,k)-P(g,k); if(!(den.b>0)||!(num.a>0)) return crude; R z=dn(num.a/den.b); return J(max(crude.a,min(1.0,z))); }
// lower bound of Y_a (first match has colour a), valid for every weight of the other large colour in the interval x; the rest has square sum <= B.
// Words without the other colour have mass g^k, the rest of q^k; f0>=f1, so g^k may be taken at its lower end. x+g(1-z)=q-gz is largest at the lower end of g.
R Ya(R a,J x,R B,bool per_sq){ J q=J(1)-J(a),g=q-x; if(!(g.a>0)) return 0; J be=cl(J(B)/(g*g),0,1),nb=cl(J(1)-be,0,1); R S=0; J gk(1),qk(1),nk(1),nk1(1); int K=(int)(6.5/sqrt(x.b*x.b+a*a+B))+3;
  auto F=[&](R w,int k)->R{ // lower bound of [(1-w)^k(2-w)-(q-w)^k(1+q-w)] or of the same divided by a
    J c=cl(q-J(w)); if(per_sq){ J z=J(k+1)*P(J(c.a),k); if(k) z=z+J(k)*P(J(c.a),k-1); return z.a; } J o=cl(J(1)-J(w)); return max(0.0,(P(J(o.a),k)*(J(1)+J(o.a))-P(J(c.b),k)*(J(1)+J(c.b))).a); };
  for(int k=0;k<K;k++){ R w0=min((g*(J(1)-nk)).b,1.0),w1=min((q-J(g.a)*J((x.b>0&&k?absent(q,g,B,k,nk1):nk1).a)).b,q.b); R f0=F(max(0.0,w0),k),f1=(x.b>0&&k)?min(f0,F(max(w1,0.0),k)):f0; J t=J(gk.a)*J(f0)+J(max(0.0,(J(qk.a)-J(gk.a)).a))*J(f1); S=dn(S+t.a); gk=gk*g; qk=qk*q; nk1=nk; nk=nk*nb; }
  S=max(S,0.0); return per_sq?S:max(0.0,dn(a*S)); }
R both(R x,R h,R B){ return dn(Ya(x,J(h),B,false)+Ya(h,J(x),B,false)); }
 struct Rho{ map<pair<int,int>,R> t; R cell(int i,int j){ auto f=t.find({i,j}); if(f!=t.end()) return f->second; // x in [i,i+1]*r*.03, s2 = r^2 with r in 1.008^[j,j+1]
    R r0=pow(1.008,j)*(1-1e-12),r1=pow(1.008,j+1)*(1+1e-12),x1=min(1.0,(i+1)*.015*r1),x0=i*.015*r0; auto B=[&](R a){ return up(up(r1*r1)-dn(x0*x0)-dn(a*a)); }; R a=0,s2=dn(r0*r0); R top=0; for(R z:{.02,.01,.005}) if(dn(Ya2(z*r0,J(x0,x1),B(0))*s2)>1){top=z*r0;break;} a=top; if(top>0) while(a<1){ R b=B(a); if(b<=0){a=1;break;} R y=Ya(a,J(x0,x1),b,false),n=sqrt(y*s2)*(1-1e-10); if(n<=a*1.008) break; a=n; } return t[{i,j}]=min(a,1.0); }
  R direct(R x0,R x1,R s0,R s1){ auto B=[&](R a){ return up(s1-dn(x0*x0)-dn(a*a)); }; R a=0; for(R z:{.02,.01,.005}) if(dn(Ya2(z*sqrt(s0),J(x0,x1),B(0))*s0)>1){a=z*sqrt(s0);break;} if(a>0) while(a<1){ R b=B(a); if(b<=0) return 1; R n=sqrt(Ya(a,J(x0,x1),b,false)*s0)*(1-1e-10); if(n<=a*1.0002) break; a=n; } return min(a,1.0); }
  R Ya2(R a,J x,R B){ // Y_z/z^2 for every z in (0,a] and every weight in the interval x
    J q=J(1)-J(a),g=q-x; if(!(g.a>0)) return 0; J be=cl(J(B)/(g*g),0,1),nb=cl(J(1)-be,0,1),gz=J(1)-x; R S=0; J gk(1),qk(1),nk(1),nk1(1); int K=(int)(6.5/sqrt(x.b*x.b+B))+3; for(int k=0;k<K;k++){ auto F=[&](R w){ J c=cl(q-J(w)); J z=J(k+1)*P(J(c.a),k); if(k) z=z+J(k)*P(J(c.a),k-1); return z.a; }; R f0=F(min(1.0,max(0.0,(gz*(J(1)-nk)).b))),f1=(x.b>0&&k)?min(f0,F(min(1.0,(J(1)-J(gz.a)*J(nk1.a)).b))):f0; J t=J(gk.a)*J(f0)+J(max(0.0,(J(qk.a)-J(gk.a)).a))*J(f1); S=dn(S+t.a); gk=gk*g; qk=qk*q; nk1=nk; nk=nk*nb; } return S; }
  R get(R xl,R xh,R sl,R sh){ int j0=floor(log(sl)/2/log(1.008)-1e-9),j1=floor(log(sh)/2/log(1.008)+1e-9); R m=INF; for(int j=j0;j<=j1;j++){ R r0=pow(1.008,j)*(1-1e-12),r1=pow(1.008,j+1)*(1+1e-12); int i0=max(0.0,floor(xl/(.015*r1)-1e-9)),i1=floor(xh/(.015*r0)+1e-9); for(int i=i0;i<=i1;i++) m=min(m,cell(i,j)); } return m; } };
bool partS(int n,R d,R bmin){ static Rho rho; long boxes=0; R cm=4; while(4/(cm*cm)-1/(1+cm*cm)>=d-1e-9) cm+=.03; if(n>0) bmin=.9999/sqrt((n+1)*(1+cm*cm)); // b in geometric slices; boxes in (x/b,h/b)
  for(R b1=1;b1>bmin;){ R b0=max(bmin,b1/(n==0?1.01:n<10?1.004:n<40?1.01:1.02)); struct Q{R a,b,c,d;}; vector<Q> q{{0,cm,0,cm}}; while(!q.empty()){ Q z=q.back();q.pop_back(); if(++boxes>8000000){printf("limit n=%d b=%g\n",n,b1);return false;} R A1=up(z.b*z.b+z.d*z.d)*(1+1e-15),A0=(z.a*z.a+z.c*z.c)*(1-1e-15); R X1=(J(A1)/(J(1)+J(A1))).b; if(X1<d||A0>cm*cm) continue; R x0=dn(z.a*b0),h0=dn(z.c*b0); if(x0+h0+b0>1+1e-12) continue; bool done=false; R wd=max(z.b-z.a,z.d-z.c);
      if(wd<.27){ R B=up(b1*b1); if(up(X1-both(x0,h0,B))<d) done=true; R x1=min(1.0,up(z.b*b1)),h1=min(1.0,up(z.d*b1));
        auto fits=[&](R r){ // is there m with total weight allowed?
          for(int m=1;m<=n-1;m++){ if(m*x1*x1<h0*h0*(1-1e-12)) continue; if(r>0&&m*r*r>h1*h1*(1+1e-12)) break; R sum=m==1?h1:h1*sqrt((R)m); if(m>1&&r>0) sum=min(sum,h1*h1/r); R rest=1-x1-sum*(1+1e-12)-1e-14; if(rest<=0||rest*rest<=B*(n-m)*(1+1e-12)) return true; } return false; };
        if(!done&&n&&!fits(0)) done=true; if(!done&&wd<.14){ R s0=(1+A0)*b0*b0*(1-1e-14),s1=(1+A1)*b1*b1*(1+1e-14); R r=(n&&n<8&&wd<.05)?rho.direct(x0,x1,s0,s1):rho.get(x0,x1,s0,s1); if(r>h1||r>x1||(n&&!fits(r*(1-1e-12)))) done=true; }
        if(!done&&z.c>z.b){ R lo=A0/2*(1-1e-14),hi=(A1+z.b*z.b)/2*(1+1e-14); int N=1+(int)((hi-lo)/(.07*lo)); done=true; for(int i=0;i<N&&done;i++){ R u=lo+(hi-lo)*i/N*(1-1e-14),v=(lo+(hi-lo)*(i+1)/N)*(1+1e-13); R s=max(0.0,A0-v)*(1-1e-14); if(up(X1-both(sqrt(u)*b0*(1-1e-14),sqrt(s)*b0*(1-1e-14),B))>=d) done=false; } } }
      if(done) continue; if(wd<1e-5){ printf("stuck n=%d %g %g %g\n",n,z.a,z.c,b1); return false; } if(z.b-z.a>=z.d-z.c){R t=(z.a+z.b)/2;q.push_back({z.a,t,z.c,z.d});q.push_back({t,z.b,z.c,z.d});}else{R t=(z.c+z.d)/2;q.push_back({z.a,z.b,z.c,t});q.push_back({z.a,z.b,t,z.d});} }
    b1=b0; } printf("  |S|>=2 excluded n=%d d=%.6f b>=%g boxes %ld\n",n,d,bmin,boxes); fflush(stdout); return true; }

// ---------- bounds uniform in b (all b in (0,b0]) ----------
inline J El(J z){ return Ex(J(0)-z); } // exp(-z)
// Sum_{k>=0} b f(kb) >= int f - b0*(sum of upward jumps of the cell minima); f(t)>=cell value; returns the lower bound of the sum
struct Abel{ R tot=0,prev=0,b0,st; Abel(R b,R h):b0(b),st(h){} void add(R v){ tot=dn(tot+dn(v*st)); if(v>prev) tot=dn(tot-up(up(v-prev)*b0)); prev=v; } R end(){ return dn(tot-up(fabs(prev)*b0)); } };
// Y_a for a=al*b, other large colour of weight between xa*b and xi*b, ordinary square sum <= b^2. sq=1: Y_a/al^2 for all colours up to al
R Yun(R al,R xi,R b0,bool sq,R xa=-1){ if(xa<0) xa=xi; const R h=1.0/300; J gm=J(1)-(J(al)+J(xi))*J(b0),qm=J(1)-J(al)*J(b0); if(gm.a<.6) return 0; Abel S(b0,h); J ig=J(1)/J(gm.a);
  for(int i=0;i<1750;i++){ J t=J(i)*J(h); R t0=t.a,t1=up(t0+h*1.0000001); // mean seen weight is at most b*om, om=t/gm (+xi)
    R fs[2]; for(int s=0;s<2;s++){ J hi=J(t1)*J(ig.b)+J(s?xi:0),lo=J(t0)*J(ig.b)+J(s?xi:0); J wm=hi*J(b0); if(!(wm.b<.4)) { fs[s]=0; continue; }
      if(sq){ J z=(J(al)+hi)*J(b0); fs[s]=(J(2)*J(t0)*El(J(t1)*(J(al)+hi)*(J(1)+z))).a; }                       // ln(1-z)>=-z-z^2 for z<=.6
      else fs[s]=max(0.0,(J(2)*(El((J(t1)+J(b0))*hi*(J(1)+wm))-El(J(t0)*(J(al)+lo)))).a); }
    J no=El((J(al)+J(xi))*J(t1)*J(ig.b)),all=El(J(al)*J(t1)/J(qm.a)); J yes=J(all.a)*cl(J(1)-El(J(xa)*J(t0)),0,1); J v=J(no.a)*J(fs[0])+J(max(0.0,yes.a))*J(min(fs[0],fs[1])); S.add(max(0.0,v.a)); }
  R r=max(0.0,S.end()); return sq?r:max(0.0,dn(al*r)); }
R Xc(R c){ J a=Sq(J(c)); return (a/(J(1)+a)).b; }
void partU(){ char s[200]; R d3=Dlow(3000,bestx(3000)),d2=Dlow(2000,bestx(2000)); { // c-window for n>=3000: X-Y<D_3000 for c in [.49,1.13] and [2.35,4], eps<=.0184
    bool ok=true; auto uni=[&](R a,R b){ while(a<b){ R y=Yun(a,0,.0025,false),h=.06; while(up(Xc(a+h)-y)>=d3&&h>1e-6) h*=.75; if(h<=1e-6){ok=false;printf("uniform window stuck %g\n",a);return;} a+=h*.99999; } }; uni(.49,1.13);uni(2.35,4);
    for(R e1=.0184;e1>.0025&&ok;e1/=1.006){ R e0=e1/1.006*(1-1e-12); for(int k=0;k<2&&ok;k++){ R a=k?2.35:.49,b=k?4:1.13; while(a<b){ R z=dn(a*e0),x=dn(dn(z)/(1+z))*(1-1e-15),y=Ylower(x,up(e1*e1)),h=.07; while(up(Xc(a+h)-y)>=d3&&h>1e-6) h*=.75; if(h<=1e-6){ok=false;printf("direct window stuck %g %g\n",a,e1);break;} a+=h*.99999; } } }
    sprintf(s,"c-window [1.13,2.35] for n>=3000, d=%.6f",d3); say(ok,s); }
  { R b0=.001,cm=4; long nb=0; bool ok=true; struct Q{R a,b,c,d;}; vector<Q> q{{0,cm,0,cm}}; while(!q.empty()&&ok){ Q z=q.back();q.pop_back(); if(++nb>50000){ok=false;puts("limit");break;} R A1=up(z.b*z.b+z.d*z.d)*(1+1e-15),A0=(z.a*z.a+z.c*z.c)*(1-1e-15),X1=(J(A1)/(J(1)+J(A1))).b,wd=max(z.b-z.a,z.d-z.c); if(X1<d2||A0>=16) continue; bool done=false; if(wd<.11){ auto two=[&](R x,R h){return dn(Yun(x,h,b0,false)+Yun(h,x,b0,false));}; done=up(X1-two(z.a,z.c))<d2;
        if(!done&&z.d<1.3){ R r=up(sqrt(up(1+z.d*z.d)))*(1+1e-15),xi=up(z.b/r)*(1+1e-15),xa=max(0.0,dn(z.a/r)*(1-1e-15)),b1=up(b0*r),f=(J(1+A0)/(J(r)*J(r))).a*(1-1e-14),goal=up(z.d/r)*(1+1e-15),a=0; for(R t=.02;t<.8;t+=.02){ if(dn(Yun(t,xi,b1,true,xa)*f)>1) a=t; else break; } // every colour a<=h of S would have X_a<Y_a
          if(a>0) while(a<goal){ R n=sqrt(dn(Yun(a,xi,b1,false,xa)*f))*(1-1e-10); if(n<=a*1.004) break; a=n; } done=a>=goal; }
        if(!done&&z.c>z.b){ R lo=A0/2*(1-1e-14),hi=(A1+z.b*z.b)/2*(1+1e-14); int N=1+(int)((hi-lo)/(.06*lo)); done=true; for(int i=0;i<N&&done;i++){ R u=(lo+(hi-lo)*i/N)*(1-1e-14),v=(lo+(hi-lo)*(i+1)/N)*(1+1e-13),w=max(0.0,A0-v)*(1-1e-13); if(up(X1-two(sqrt(u)*(1-1e-14),sqrt(w)*(1-1e-14)))>=d2) done=false; } } }
      if(done) continue; if(wd<1e-4){ok=false;printf("two-colour part stuck %g %g\n",z.a,z.c);break;} if(z.b-z.a>=z.d-z.c){R t=(z.a+z.b)/2;q.push_back({z.a,t,z.c,z.d});q.push_back({t,z.b,z.c,z.d});}else{R t=(z.c+z.d)/2;q.push_back({z.a,z.b,z.c,t});q.push_back({z.a,z.b,t,z.d});} }
    sprintf(s,"|S|>=2 for n>=2000 and b<=.001, d=%.6f, boxes %ld",d2,nb); say(ok,s); }
  { R r=lemL(1.13,2.35,.0184); sprintf(s,"Lemma L for n>=3000, ratio %.4f",r); say(r<1,s); }
  { // scale derivative for m>=10^4: eps=1/sqrt(m)<=.01
    const R e0=.01,h=1.0/600; R worst=INF; J e(0,e0); int nc=160; for(int ic=0;ic<nc;ic++){ J c(1.13+1.22*ic/nc-1e-9,1.13+1.22*(ic+1)/nc+1e-9); J q=J(1)/(J(1)+c*e),cq=c*q; Abel S(e0,h); for(int i=0;i<25*600;i++){ J t(i*h*(1-1e-15),(i+1)*h*(1+1e-15)); J T=q*t; R lam=max(1.4,4.9-2.7*t.a); int N=9+(int)(20*T.b); R mn=INF; for(int j=0;j<N;j++){ J f(1-pow((j+1.0)/N,2)-1e-12,1-pow((R)j/N,2)+1e-12); f=cl(f,0,1); J om=T*f,dl=T*cl(J(1)-f,0,1); J w=om*e,v=q-w,un=q*e; /* u=un*eps */ J z=(om+un)*e; // w+u
            J L(El(t*(om+un)*(J(1)+z)).a,El(cl(J(t.a)-J(e0))*J(om.a)).b); if(!(z.b<.5)) { mn=-10; break; } R grow=Ex(T*e/(J(1)-z)).b; J E2(El(t*(cq+om)*(J(1)+(cq+om)*e/(J(1)-(cq+om)*e))).a,El(t*(cq+om)).b);
            J inner=cq*om*(J(1)-w)-J(1,grow)*(om*om+v*q)+v*(om+un)*T; J val=L*inner+E2*(v*q-(cq+om)*dl-T*q*e)+J(lam)*dl; mn=min(mn,val.a); }
          J tot=J(mn)-J(lam)*q*Sq(t)*e/J(2); J wt=(t+e)*J(El(c*t).a,El(cq*t).b); S.add((wt*J(tot.a)).a); }
      R r=dn(S.end()-2e-5); worst=min(worst,(cq*J(r)).a); }
    sprintf(s,"scale derivative for m>=10^4, Z*sqrt(m)>=%.4f",worst); say(worst>0,s); } }
// ---------- Y(x,beta) increases with eps at fixed c ----------
// explicit derivative: with h(y)=(1+y)y^k, u=q b^k, a=x+u, L=x u+2 beta k q b^(k-1):
//   dY/dlog eps = q Y + x sum_k q^k { h'(a)(x q - L) + h'(u) L - x k [h(a)-h(u)] }.   Dual numbers give its own two partial derivatives.
struct V2{ J v,s,r; V2(J a=J(0),J b=J(0),J c=J(0)):v(a),s(b),r(c){} };
inline V2 operator+(V2 a,V2 b){return V2(a.v+b.v,a.s+b.s,a.r+b.r);} inline V2 operator-(V2 a,V2 b){return V2(a.v-b.v,a.s-b.s,a.r-b.r);}
inline V2 operator*(V2 a,V2 b){return V2(a.v*b.v,a.v*b.s+a.s*b.v,a.v*b.r+a.r*b.v);} inline V2 operator*(J c,V2 a){return V2(c*a.v,c*a.s,c*a.r);}
V2 pw(V2 y,int k){ if(k<=0) return V2(J(1)); J p=P(cl(y.v,0),k-1); return V2(p*y.v,J(k)*p*y.s,J(k)*p*y.r); }
V2 slope(J c,J e){ J z=c*e,qv=J(1)/(J(1)+z),xv=z*qv,d=xv*qv,m=J(0)-d,be=Sq(e); V2 x(xv,d,d),q(qv,m,m),B(be,J(2)*be),b=V2(J(1))-B; b.v=cl(b.v,0,1); V2 one(J(1)),Q=one,bk=one,bm(J(0)),S; int K=(int)(72/xv.a)+4;
  for(int k=0;k<K;k++){ V2 u=q*bk,a=x+u; V2 L=x*u; if(k) L=L+J(2.0*k)*(B*(q*bm)); V2 ak=pw(a,k),uk=pw(u,k),ha=(one+a)*ak,hu=(one+u)*uk,da=ak,du=uk; if(k){ da=da+J(k)*((one+a)*pw(a,k-1)); du=du+J(k)*((one+u)*pw(u,k-1)); }
    S=S+Q*((q-J(k)*x)*(ha-hu)+da*(x*q-L)+du*L); Q=Q*q; bm=bk; bk=bk*b; }
  J t=J(-1,1)*J(200)*P(J(K),4)*P(qv,K)/xv; return x*(S+V2(t,t,t)); } // k-th term and its partials are below 100 k^4 q^k
void partM(R e0,R e1,R c0,R c1){ struct Q{R a,b,c,d;}; vector<Q> q; for(R e=e0;e<e1;e*=1.13)for(R c=c0;c<c1;c*=1.13) q.push_back({e,min(e1,e*1.13),c,min(c1,c*1.13)}); long n=0; bool ok=true; while(!q.empty()&&ok){ Q z=q.back();q.pop_back(); n++; R em=sqrt(z.a*z.b),cm=sqrt(z.c*z.d),hs=log(z.b/z.a)*.5000001+1e-12,hr=log(z.d/z.c)*.5000001+1e-12; J m=slope(J(cm),J(em)).v; if(!(m.a>0)){ok=false;printf("slope not positive %g %g\n",em,cm);break;}
    V2 w=slope(J(z.c,z.d),J(z.a,z.b)); R A=max(fabs(w.s.a),fabs(w.s.b)),C=max(fabs(w.r.a),fabs(w.r.b)); if(m.a-(A*hs+C*hr)*(1+1e-12)>0) continue; if(n>5000000||hs<1e-8){ok=false;break;} if(A*hs>C*hr){q.push_back({z.a,em,z.c,z.d});q.push_back({em,z.b,z.c,z.d});}else{q.push_back({z.a,z.b,z.c,cm});q.push_back({z.a,z.b,cm,z.d});} }
  char s[200]; sprintf(s,"Y increases with eps at fixed c: eps [%g,%g], c [%g,%g], boxes %ld",e0,e1,c0,c1,n); say(ok,s); }
int whole(const char*s){ char*e; long v=strtol(s,&e,10); if(!*s||*e||v<0||v>1000000){ fprintf(stderr,"not a whole number: %s\n",s); exit(2);} return v; }
int usage(){ fputs("usage: ref_cert L n1 n2 (2<=n1<=n2<=3000) | Z m1 m2 (2<=m1<=m2<=3086) | S n1 n2 (2<=n1<=n2<=200) | S0 n0 bmin | one | U | M\n",stderr); return 2; }
int main(int c,char**v){ if(c<2) return usage(); { string m=v[1]; if(m=="L"||m=="Z"||m=="S"){ if(c!=4) return usage(); int a=whole(v[2]),b=whole(v[3]); if(a<2||b<a||b>(m=="L"?3000:m=="Z"?3086:200)) return usage(); } // Z: blocks of m rest on Lemma 4, certified for eps>=.018 only
    else if(m=="S0"){ if(c!=4||whole(v[2])<2||!(atof(v[3])>0&&atof(v[3])<1)) return usage(); } else if((m!="one"&&m!="U"&&m!="M")||c!=2) return usage(); } char s[200]; if(!strcmp(v[1],"L")) partL(atoi(v[2]),atoi(v[3])); if(!strcmp(v[1],"Z")) partZ(atoi(v[2]),atoi(v[3]));
  if(!strcmp(v[1],"S")){ bool ok=true; int cases=0; for(int n=atoi(v[2]);n<=atoi(v[3]);n++){ cases++; W w; R x0=bestx(n); w.d=Dlow(n,x0); if(n<40) for(R z=.94;z<1.08;z+=.01) w.d=max(w.d,Dlow(n,x0*z)); ok=partS(n,w.d,.9999/sqrt((n+1)*18.5))&&ok; } ok=ok&&cases==atoi(v[3])-atoi(v[2])+1; sprintf(s,"|S|>=2, n=%s..%s",v[2],v[3]); say(ok,s); }
  if(!strcmp(v[1],"S0")){ int n=atoi(v[2]); R d=Dlow(n,bestx(n)); bool ok=partS(0,d,atof(v[3])); sprintf(s,"|S|>=2, every n>=%d, b>=%s, d=%.6f",n,v[3],d); say(ok,s); }
  if(!strcmp(v[1],"U")) partU();
  if(!strcmp(v[1],"M")){ partM(.1,1,.26,6.8); partM(.018,.1,.45,4.5); }
  if(!strcmp(v[1],"one")){ R d=0; for(R x=.4;x<.7;x+=.01) d=max(d,Dlow(2,x)); bool ok=true; function<void(R,R)> go=[&](R a,R b){ if(a>0&&up((b<1?Xq(J(b),J(1)).b:1.0)-Ylower(a,1))<d) return; if(b<1&&Xq(J(b),J(1)).b<d) return; if(b-a<1e-6){ok=false;return;} R m=(a+b)/2; go(a,m); go(m,b); }; go(0,1); sprintf(s,"D(p(1,x))<D(p(2,x0))=%.6f",d); say(ok,s); }
  puts(fails?"SOME FAILED":"ALL OK"); return fails?1:0; }
