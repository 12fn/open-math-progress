// Weights of the rhombic staircase tableaux from Definitions 3.7 and 3.8 of Corteel, Mandelshtam and Williams
// (arXiv:1510.05023), u = 1, column by column. No relation of the matrix ansatz is used. All numbers are residues mod P.
// A horizontal strip is open (its last label is alpha or gamma), closed by beta (all later tiles weigh 1) or
// closed by delta (q per square, q^2 per tall rhombus). Strips closed by beta can be forgotten; of the others
// only the numbers x (open) and d (closed by delta) matter. State vector: S[x][d].
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <random>
#include <algorithm>
typedef unsigned long long u; typedef __uint128_t W;
static u P;
static inline u add(u a,u b){u c=a+b;return c>=P?c-P:c;}
static inline u sub(u a,u b){return a>=b?a-b:a+P-b;}
static inline u mul(u a,u b){return (W)a*b%P;}
static u pw(u a,u e){u r=1%P;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
[[maybe_unused]] static u inv(u a){return pw(a,P-2);}
struct Term{int x,d;u w;};            // to x open strips, d more delta strips
struct Rates{
  u al,be,ga,de,q; int X,G;           // X: most open strips, G: most grey letters
  std::vector<std::vector<std::vector<Term>>> col[2]; std::vector<std::vector<Term>> grey; std::vector<u> qp;
  // one column with diagonal label D (al or de) or E (be or ga), x open strips to cross, then g short rhombi
  std::vector<Term> column(int letter,int g,int x){
    // cur[last label][open strips so far][deltas so far]; labels 0=al 1=be 2=ga 3=de; al, ga end the column
    int s=x+2; std::vector<u> cur(4*s*s,0),nx; auto at=[&](std::vector<u>&v,int l,int a,int b)->u&{return v[(l*s+a)*s+b];};
    if(letter){at(cur,0,1,0)=al;at(cur,3,0,1)=de;} else {at(cur,1,0,0)=be;at(cur,2,1,0)=ga;}
    u lab[4]={al,be,ga,de},emp[4]={1%P,q,q,1%P};
    for(int k=0;k<x;k++){ nx.assign(4*s*s,0);
      for(int l=0;l<4;l++)for(int a=0;a<=k+1;a++)for(int b=0;a+b<=k+1;b++){u v=at(cur,l,a,b); if(!v)continue;
        u&t=at(nx,l,a+1,b); t=add(t,mul(v,emp[l]));
        if(l==1||l==3)for(int h=0;h<4;h++){u&z=at(nx,h,a+(h==0||h==2),b+(h==3)); z=add(z,mul(v,lab[h]));}}
      cur.swap(nx);}
    u q2=mul(q,q),e2[4]={1%P,q,q2,q};
    for(int k=0;k<g;k++){ nx.assign(4*s*s,0);
      for(int l=0;l<4;l++)for(int a=0;a<=x+1;a++)for(int b=0;a+b<=x+1;b++){u v=at(cur,l,a,b); if(!v)continue;
        u&t=at(nx,l,a,b); t=add(t,mul(v,e2[l]));
        if(l==1||l==3){u&z=at(nx,0,a,b); z=add(z,mul(v,al)); u&y=at(nx,2,a,b); y=add(y,mul(v,mul(ga,q)));}}
      cur.swap(nx);}
    std::vector<Term> out; for(int a=0;a<=x+1;a++)for(int b=0;a+b<=x+1;b++){u v=0;for(int l=0;l<4;l++)v=add(v,at(cur,l,a,b)); if(v)out.push_back({a,b,v});}
    return out;}
  Rates(u a,u b,u c,u d,u Q,int X_,int G_):al(a),be(b),ga(c),de(d),q(Q),X(X_),G(G_){
    for(int l=0;l<2;l++){col[l].resize(G+1);for(int g=0;g<=G;g++)for(int x=0;x<=X;x++)col[l][g].push_back(column(l,g,x));}
    // a grey letter: every open strip gets a tall rhombus: empty (q), beta, or delta*q
    std::vector<std::vector<u>> B(X+1,std::vector<u>(X+1,0)); for(int i=0;i<=X;i++){B[i][0]=1%P;for(int j=1;j<=i;j++)B[i][j]=add(B[i-1][j-1],j<i?B[i-1][j]:0);}
    for(int x=0;x<=X;x++){std::vector<Term> t; for(int i=0;i<=x;i++)for(int j=0;i+j<=x;j++){u w=mul(mul(B[x][i],B[x-i][j]),mul(pw(q,x-i-j),mul(pw(be,i),pw(mul(de,q),j)))); if(w)t.push_back({x-i-j,j,w});} grey.push_back(t);}
    qp.assign(2*X+3,1%P); for(size_t i=1;i<qp.size();i++)qp[i]=mul(qp[i-1],q);}
  typedef std::vector<u> St; int s()const{return X+1;}
  St start()const{St v(s()*s(),0);v[0]=1%P;return v;}
  void step(const St&v,St&o,int letter,int g,u f)const{ // letter 0=E 1=D 2=A; adds f times the result to o
    int n=s(); const auto&T=letter==2?grey:col[letter][g];
    for(int x=0;x<n;x++)for(int d=0;x+d<n;d++){u c=v[x*n+d]; if(!c)continue; c=mul(mul(c,f),qp[letter==2?2*d:d]);
      for(const Term&t:T[x]) if(t.x+t.d+d<n){u&z=o[t.x*n+t.d+d]; z=add(z,mul(c,t.w));}}}
  u weight(const std::string&w)const{St v=start();int g=0;for(char c:w){St o(v.size(),0);step(v,o,c=='E'?0:c=='D'?1:2,g,1%P);v.swap(o);g+=c=='A';}u r=0;for(u x:v)r=add(r,x);return r;}
};
// totals Z[r][n] = sum over words of weight * xi^(number of D), for r<=G, n<=X
[[maybe_unused]] static std::vector<std::vector<u>> totals(const Rates&T,u xi,int Nmax){
  std::vector<std::vector<u>> Z(T.G+1,std::vector<u>(T.X+1,0)); std::vector<Rates::St> v(T.G+1,Rates::St(T.s()*T.s(),0)); v[0]=T.start(); Z[0][0]=1%P;
  for(int N=1;N<=Nmax;N++){std::vector<Rates::St> o(T.G+1,Rates::St(T.s()*T.s(),0));
    for(int g=0;g<=T.G&&g<N;g++){int n=N-1-g; if(n<0||n>T.X)continue;
      if(n+1<=T.X){T.step(v[g],o[g],0,g,1%P);T.step(v[g],o[g],1,g,xi);} if(g+1<=T.G)T.step(v[g],o[g+1],2,g,1%P);}
    v.swap(o); for(int g=0;g<=T.G&&g<=N;g++)if(N-g<=T.X){u r=0;for(u x:v[g])r=add(r,x);Z[g][N-g]=r;}}
  return Z;}
[[maybe_unused]] static bool isprime(u n){ if(n<2)return false; for(u d:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%d==0)return n==d;}
  u s=P; P=n; u d=n-1;int r=0;while(d%2==0){d/=2;r++;} bool ok=true;
  for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,d);if(x==1||x==n-1)continue;bool c=false;for(int i=1;i<r;i++){x=mul(x,x);if(x==n-1){c=true;break;}}if(!c){ok=false;break;}} P=s;return ok;}
[[maybe_unused]] static u bigprime(int L){u n=((1ULL<<61)/L)*L+1; while(!isprime(n))n+=L; return n;}
[[maybe_unused]] static u root(int L,std::mt19937_64&g){while(1){u q=pw(1+g()%(P-1),(P-1)/L);bool ok=true;for(int d=1;d<L;d++)if(pw(q,d)==1)ok=false;if(ok)return q;}}
[[maybe_unused]] static void words(int n,int r,std::string&w,std::vector<std::string>&o){if(!n&&!r){o.push_back(w);return;} if(n)for(char c:{'E','D'}){w+=c;words(n-1,r,w,o);w.pop_back();} if(r){w+='A';words(n,r-1,w,o);w.pop_back();}}
