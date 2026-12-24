// Z_(n,r)(xi) by a column rule for the tableaux, at random points modulo primes p = 1 mod L. Numbers refer to the paper.
// Written by the AI referee of the notes behind the paper; only labels and comments were adapted.
// Non-vanishing mod p proves non-vanishing over C. Vanishing at two random points for two primes: evidence with error about 1e-14.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
u64 P; u64 mul(u64 a,u64 b){return (unsigned __int128)a*b%P;} u64 add(u64 a,u64 b){a+=b;return a>=P?a-P:a;} u64 sub(u64 a,u64 b){return a>=b?a-b:a+P-b;} u64 pw(u64 a,ll e){ if(e<0){return pw(pw(a,P-2),-e);} u64 r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;} u64 inv(u64 a){return pw(a,P-2);}
mt19937_64 rng(4711); u64 rnd(){return rng()%(P-3)+2;}
bool isp(u64 n){ if(n%2==0)return false; for(u64 d=3;d*d<=n;d+=2)if(n%d==0)return false; return true;}
u64 prime(int L,int skip){ u64 p=(2000000000ull/L+rng()%1000000)*L+1; for(;;p+=L)if(isp(p)&&!skip--)return p; }
u64 root(int L){ for(;;){u64 g=pw(rnd(),(P-1)/L); bool ok=true; for(int d=1;d<L;d++)if(pw(g,d)==1)ok=false; if(ok)return g;} }
struct Tot{ int N,R; vector<vector<u64>> Z; typedef vector<vector<u64>> M;
  Tot(int N,int R,u64 al,u64 be,u64 ga,u64 de,u64 q,u64 xi):N(N),R(R),Z(N+1,vector<u64>(R+1)){
    vector<u64> qp(4*(N+R)+9,1); for(size_t i=1;i<qp.size();i++)qp[i]=mul(qp[i-1],q);
    // K[c][k]: c=0,1 = closest label below is b/u or d; polynomials [x new deltas][y kept]; separate alpha-ends and gamma-ends
    int S=N+2; auto Z2=[&]{return M(S,vector<u64>(S,0));};
    vector<M> openG(N+1,Z2()),endA(N+1,Z2()),endG(N+1,Z2()),H(N+1,Z2());
    for(int k=0;k<=N;k++){ M c0=Z2(),c1=Z2(); c0[0][0]=be; if(1<S)c1[1][0]=mul(xi,de);
      // alpha / gamma at the bottom
      endA[k][0][k+1]=mul(xi,al); endG[k][0][k+1]=mul(ga,qp[k]);
      // a bottom label must know its type because of xi: xi already multiplied
      for(int m=0;m<k;m++){ int rest=k-m-1; M n0=Z2(),n1=Z2(); for(int x=0;x<=m+1;x++)for(int y=0;y<=m;y++){u64 a=c0[x][y],b=c1[x][y]; if(!a&&!b)continue; u64 s=add(a,b);
          n0[x][y+1]=add(n0[x][y+1],mul(a,q)); n1[x][y+1]=add(n1[x][y+1],b); n0[x][y]=add(n0[x][y],mul(s,be)); n1[x+1][y]=add(n1[x+1][y],mul(s,de));
          endA[k][x][y+1+rest]=add(endA[k][x][y+1+rest],mul(s,al)); endG[k][x][y+1+rest]=add(endG[k][x][y+1+rest],mul(s,mul(ga,qp[rest]))); } c0=n0;c1=n1; }
      for(int x=0;x<S;x++)for(int y=0;y<S;y++)openG[k][x][y]=add(c0[x][y],c1[x][y]);
      M h=Z2();h[0][0]=1;for(int m=0;m<k;m++){M n=Z2();for(int x=0;x<=m;x++)for(int y=0;y<=m;y++)if(h[x][y]){u64 a=h[x][y];n[x][y+1]=add(n[x][y+1],mul(a,q));n[x][y]=add(n[x][y],mul(a,be));n[x+1][y]=add(n[x+1][y],mul(a,mul(de,q)));}h=n;} H[k]=h; }
    vector<M> prev; for(int t=0;t<=R;t++){ u64 g=0;for(int j=0;j<t;j++)g=add(g,qp[j]); u64 br=add(qp[t],mul(g,add(al,mul(ga,qp[t])))); u64 g2=qp[2*t];
      vector<M> G(N+1); for(int k=0;k<=N;k++){G[k]=Z2();for(int x=0;x<S;x++)for(int y=0;y<S;y++)G[k][x][y]=add(add(mul(openG[k][x][y],br),endA[k][x][y]),mul(endG[k][x][y],g2));}
      vector<M> cur(N+1); for(int n=0;n<=N;n++){ M o=Z2(); if(t==0&&n==0)o[0][0]=1;
        if(n)for(int i=0;i<n;i++)for(int k=0;i+k<n;k++){u64 v=mul(cur[n-1][i][k],qp[i]); if(v)for(int x=0;x<=k+1;x++)for(int y=0;x+y<=k+1;y++)if(G[k][x][y])o[i+x][y]=add(o[i+x][y],mul(v,G[k][x][y]));}
        if(t)for(int i=0;i<=n;i++)for(int k=0;i+k<=n;k++){u64 v=mul(prev[n][i][k],qp[2*i]); if(v)for(int x=0;x<=k;x++)for(int y=0;x+y<=k;y++)if(H[k][x][y])o[i+x][y]=add(o[i+x][y],mul(v,H[k][x][y]));}
        u64 s=0;for(auto&r:o)for(u64 z:r)s=add(s,z);Z[n][t]=s;cur[n]=o;} prev=cur; } } };
struct R4{u64 al,be,ga,de;}; bool rates(u64 q,u64 a,u64 b,u64 c,u64 d,R4&o){u64 x=mul(add(1,a),add(1,c)),y=mul(add(1,b),add(1,d)); if(!x||!y)return false; u64 w=sub(1,q); o.al=mul(w,inv(x));o.be=mul(w,inv(y));o.ga=sub(0,mul(mul(a,c),o.al));o.de=sub(0,mul(mul(b,d),o.be));return true;}
u64 poch(u64 x,u64 q,int n){u64 r=1;while(n-->0){r=mul(r,sub(1,x));x=mul(x,q);}return r;}
u64 gauss(int n,int k,u64 q){ vector<u64> g(k+1,0);g[0]=1;for(int i=1;i<=n;i++)for(int j=min(i,k);j>=1;j--)g[j]=add(g[j-1],mul(pw(q,j),g[j]));return g[k];}
u64 h(int m,const vector<u64>&y){vector<u64> e(m+1,0);e[0]=1;for(u64 v:y)for(int i=1;i<=m;i++)e[i]=add(e[i],mul(v,e[i-1]));return e[m];}
u64 f12(int n,int r,u64 q,u64 a,u64 b,u64 c,u64 d,u64 xi,const R4&w){ u64 S=0; vector<u64> y; auto yy=[&](int i){u64 z=mul(a,pw(q,i));return add(add(1,xi),add(z,mul(xi,inv(z))));}; for(int i=0;i<r;i++)y.push_back(yy(i));
  for(int s=0;s<=n;s++){y.push_back(yy(r+s)); u64 t=pw(sub(0,mul(xi,inv(a))),s); t=mul(t,pw(q,-(ll)r*s-s*(s-1)/2)); t=mul(t,gauss(r+s,s,q)); u64 qr=pw(q,r); t=mul(t,mul(poch(mul(mul(a,b),qr),q,s),mul(poch(mul(mul(mul(a,c),qr),inv(xi)),q,s),poch(mul(mul(a,d),qr),q,s)))); t=mul(t,poch(mul(mul(mul(a,b),mul(c,d)),pw(q,2*r+s)),q,n-s)); t=mul(t,h(n-s,y)); S=add(S,t);} 
  return mul(S,pw(mul(mul(w.al,w.be),inv(sub(1,q))),n)); }
long bad=0;
int md(ll x,int L){return ((x%L)+L)%L;}
int main(){ setvbuf(stdout,0,_IOLBF,0);
  // formula (4), generic q and roots of unity
  { long c=0; for(int L=1;L<=9;L++)for(int rep=0;rep<3;rep++){P=prime(max(L,1),rep);u64 q=L==1?rnd():root(L);u64 a=rnd(),b=rnd(),cc=rnd(),d=rnd(),xi=rnd();R4 w;if(!rates(q,a,b,cc,d,w))continue;Tot T(9,8,w.al,w.be,w.ga,w.de,q,xi);for(int n=0;n<=9;n++)for(int r=0;r<=8;r++){c++;if(T.Z[n][r]!=f12(n,r,q,a,b,cc,d,xi,w)){bad++;}}} printf("formula (4): %ld comparisons with the tableaux, bad %ld\n",c,bad); }
  // Theorem 2
  long ca=0,cz=0,early=0; for(int L=2;L<=8;L++){ int N=min(2*L+3,17),R=min(2*L+1,13);
    for(int i=0;i<L;i++)for(int j=-1;j<L;j++){ // j=-1: tau random; then sigma = 1/(tau q^i), i plays e.
      bool B=j<0; vector<vector<array<int,5>>> z(N+1,vector<array<int,5>>(R+1,{0,0,0,0,0})); 
      for(int rep=0;rep<2;rep++){P=prime(L,rep);u64 q=root(L);u64 tau=B?rnd():pw(q,-i),sig=B?mul(inv(tau),pw(q,-i)):pw(q,-j);u64 a=rnd(),d=rnd(),xi=rnd();R4 w;
        auto go=[&](u64 a,u64 b,u64 c,u64 d,u64 x,int k){if(!rates(q,a,b,c,d,w)){printf("bad point\n");return;}Tot T(N,R,w.al,w.be,w.ga,w.de,q,x);for(int n=1;n<=N;n++)for(int r=0;r<=R;r++)if(T.Z[n][r])z[n][r][k]=1;};
        go(a,mul(tau,inv(a)),mul(sig,inv(d)),d,1,0); go(a,mul(tau,inv(a)),mul(sig,inv(d)),d,xi,1); go(a,mul(sig,inv(d)),mul(tau,inv(a)),d,1,2); go(a,mul(sig,inv(d)),mul(tau,inv(a)),d,xi,4);
        if(i==j){u64 e=mul(tau,inv(a));go(a,a,e,e,1,3);} else for(auto&v:z)for(auto&u:v)u[3]=-1; }
      for(int n=1;n<=N;n++)for(int r=0;r<=R;r++){int Rr=r%L;bool cl; if(!B){int p=md(i-r,L),pp=md(j-r,L);cl=n>=p+pp+1-(p+pp+Rr>=2*L-1?L:0);if(cl&&n<p+pp+1)early++;}else cl=Rr>=1&&md(1+i-Rr,L)<=(n+r)%L&&(n+r)%L<=Rr-1;
        ca++;cz+=cl; auto&u=z[n][r]; if((u[0]==0)!=cl||(u[1]==0)!=cl||(u[2]==0)!=cl||(u[3]>=0&&(u[3]==0)!=cl)){bad++;printf("BAD Theorem 2 L%d i%d j%d n%d r%d claim %d: %d %d %d %d\n",L,i,j,n,r,cl,u[0],u[1],u[2],u[3]);} }
    } printf("Theorem 2, L=%d done: cases so far %ld, vanishing %ld, of these before the weights %ld, bad %ld\n",L,ca,cz,early,bad); }
  // tau sigma no power of q
  {long c=0;for(int L=2;L<=6;L++){P=prime(L,0);u64 q=root(L),a=rnd(),b=rnd(),cc=rnd(),d=rnd();R4 w;rates(q,a,b,cc,d,w);Tot T(12,8,w.al,w.be,w.ga,w.de,q,1);for(int n=1;n<=12;n++)for(int r=0;r<=8;r++){c++;if(!T.Z[n][r])bad++;}}printf("generic rates: %ld, bad %ld\n",c,bad);}
  // Theorem 1
  {long c=0,v=0;for(int L=2;L<=12;L++){int N=min(3*L+2,20),R=min(2*L+1,16);vector<vector<int>> z(N+1,vector<int>(R+1,0)),z2=z;for(int rep=0;rep<2;rep++){P=prime(L,rep);u64 q=root(L),x=rnd(),xi=rnd();Tot T(N,R,x,x,x,x,q,1),U(N,R,x,x,x,x,q,xi);for(int n=1;n<=N;n++)for(int r=0;r<=R;r++){z[n][r]|=T.Z[n][r]!=0;z2[n][r]|=U.Z[n][r]!=0;}}
     for(int n=1;n<=N;n++)for(int r=0;r<=R;r++){int Rr=r%L;bool cl;if(L%2==0){int m=L/2,n0=md(2*m+1-2*r,4*m);if(n0==0)n0=4*m;cl=n>=(Rr<=m?n0:n0-2*m);}else cl=Rr>=1&&md(1-Rr,L)<=(n+r)%L&&(n+r)%L<=Rr-1;c++;v+=cl;if((z[n][r]==0)!=cl||(z2[n][r]==0)!=cl){bad++;printf("BAD Theorem 1 L%d n%d r%d claim%d\n",L,n,r,cl);}}}printf("Theorem 1: %ld cases, %ld vanish, bad %ld\n",c,v,bad);}
  // Remark 10, q not a root of unity
  {long c=0,v=0;for(int i=-2;i<=9;i++)for(int j=-2;j<=9;j++){vector<vector<array<int,3>>> z(9,vector<array<int,3>>(5,{0,0,0}));for(int rep=0;rep<2;rep++){P=prime(1,rep);u64 q=rnd(),tau=pw(q,-i),sig=pw(q,-j),a=rnd(),d=rnd(),xi=rnd();R4 w;auto go=[&](u64 a,u64 b,u64 c,u64 d,u64 x,int k){rates(q,a,b,c,d,w);Tot T(8,4,w.al,w.be,w.ga,w.de,q,x);for(int n=1;n<=8;n++)for(int r=0;r<=4;r++)if(T.Z[n][r])z[n][r][k]=1;};go(a,mul(tau,inv(a)),mul(sig,inv(d)),d,1,0);go(a,mul(tau,inv(a)),mul(sig,inv(d)),d,xi,1);go(a,mul(sig,inv(d)),mul(tau,inv(a)),d,1,2);}
     for(int n=1;n<=8;n++)for(int r=0;r<=4;r++){bool cl=i>=r&&j>=r&&i+j<=2*r+n-1;c++;v+=cl;for(int k=0;k<3;k++)if((z[n][r][k]==0)!=cl){bad++;printf("BAD Remark 10 i%d j%d n%d r%d fam%d\n",i,j,n,r,k);}}}printf("Remark 10: %ld cases, %ld vanish, bad %ld\n",c,v,bad);}
  // smallest early case, L=2, r=1, n=1, tau=sigma=1
  {P=prime(2,0);u64 q=P-1,a=rnd(),d=rnd();R4 w;rates(q,a,inv(a),inv(d),d,w);Tot T(4,1,w.al,w.be,w.ga,w.de,q,1);printf("q=-1, ab=cd=1, r=1: Z for n=1..4: ");for(int n=1;n<=4;n++)printf("%llu ",T.Z[n][1]);puts("");}
  printf("TOTAL bad %ld\n",bad); }
