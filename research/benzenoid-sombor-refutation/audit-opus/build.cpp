// Own implementation of the section 5 construction, checked by counting on the actual cell set.
// modes: "so N step": h=2..N; every level d with M(d)>=M(0), d<S/100+3, S+d>=18. "rho r h0 h1 step": section 9 variant.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <algorithm>
#include <string>
using namespace std; typedef long long ll; typedef long double ld;
ll C(ll s){return (s*s+3)/12;} ll T(ll j){ll q=j/6,r=j%6;return 3*q*(q+1)+r*(q+1);} ll B(ll D){ll j=0;j=(ll)sqrtl(12*D+9)-3;while(T(j+1)<=D)j++;while(j>0&&T(j)>D)j--;return j;}
int dx[6]={1,0,-1,-1,0,1},dy[6]={0,1,1,0,-1,-1};
struct R{ll h,s,b,e;bool ok;};
int WW;vector<unsigned char>g; vector<int>st;
R measure(int a,int A){ // connectivity, hole-freeness (complement connected), s, b, e
 ll h=0,adj=0,tri=0,b=0;int off[6];for(int d=0;d<6;d++)off[d]=dy[d]*WW+dx[d]; vector<char>X(a+2),Y(A+2),Z(a+A+4);int first=-1;
 for(int y=1;y<=A;y++)for(int x=1;x<=a;x++){int v=y*WW+x;if(!g[v])continue;h++;first=v;X[x]=Y[y]=1;Z[x+y]=1;int m=0;for(int d=0;d<6;d++)if(g[v+off[d]])m|=1<<d;
  adj+=__builtin_popcount(m);for(int d=0;d<6;d++){int p=m>>d&1,q=m>>((d+1)%6)&1,r=m>>((d+2)%6)&1;tri+=p&&q;b+=p&&!q&&r;}}
 adj/=2;tri/=3; vector<char>vis(g.size());st.clear();st.push_back(first);vis[first]=1;ll c=0;while(!st.empty()){int v=st.back();st.pop_back();c++;for(int d=0;d<6;d++){int w=v+off[d];if(g[w]&&!vis[w]){vis[w]=1;st.push_back(w);}}}
 ll p=count(X.begin(),X.end(),1)+count(Y.begin(),Y.end(),1)+count(Z.begin(),Z.end(),1);ll s=3*h-adj;
 return {h,s,b,s-p,c==h&&h-adj+tri==1};}
R build(ll h,ll s,bool nine,bool&fits){ int a=s/3,A=(s+1)/3,F=(s+2)/3,t0=a+A-1-F,l=t0/2,u=t0-l; WW=a+3; g.assign((size_t)WW*(A+3),0);
 for(int y=0;y<A;y++)for(int x=0;x<a;x++)if(x+y>=l&&x+y<=a+A-2-u)g[(y+1)*WW+x+1]=1;
 ll D=C(s)-h,j=B(D),z=D-T(j); int V[6][2]={{l,0},{a-1,0},{a-1,A-1-u},{a-1-u,A-1},{0,A-1},{0,l}}; // ccw corners
 fits=true; for(int i=0;i<6;i++){int*c=V[i],*n=V[(i+1)%6],*p=V[(i+5)%6];int t=j/6+(i<j%6);if(!t)continue;
  int ln=max(abs(n[0]-c[0]),abs(n[1]-c[1])),lp=max(abs(p[0]-c[0]),abs(p[1]-c[1])); if(!ln||!lp){fits=false;continue;}
  int ux=(n[0]-c[0])/ln,uy=(n[1]-c[1])/ln,vx=(p[0]-c[0])/lp,vy=(p[1]-c[1])/lp;
  for(int r=0;r<t;r++){ll Li=t-r;if(i==0){if(nine)Li+=(r<z);else if(r==0)Li+=z;}
   for(int q=0;q<Li;q++){int x=c[0]+q*ux+r*vx,y=c[1]+q*uy+r*vy; if(x<0||x>=a||y<0||y>=A||!g[(y+1)*WW+x+1]){fits=false;continue;} g[(y+1)*WW+x+1]=0;}}}
 if(!fits)return {0,0,0,0,false}; return measure(a,A);}
int main(int ac,char**av){ string m=av[1]; ld lam=11+2*sqrtl(26.0L); ll S=5,n=0,bad=0; bool nine=m=="rho"; if(nine)lam=atof(av[2]);
 ll h0=nine?atoll(av[3]):2,h1=atoll(av[nine?4:2]),step=atoll(av[nine?5:3]); if(!nine&&ac>4)h0=atoll(av[4]); ll lastbad=0;
 for(ll h=h0;h<=h1;h+=step){while(S*S<12*h-3)S++; ld m0=B(C(S)-h); ll lim=nine?S:S/100+2; ld bestv=m0;if(nine)for(ll d=1;d<=lim;d++)bestv=max(bestv,(ld)B(C(S+d)-h)-lam*d);
  for(ll d=0;d<=lim;d++){ld M=B(C(S+d)-h)-lam*d; if(nine?M<bestv-1e-12L:M<m0)continue; ll s=S+d;if(s<18)continue; bool fits;R r=build(h,s,nine,fits);n++;
   if(!fits||!r.ok||r.h!=h||r.s!=s||r.b!=B(C(s)-h)||r.e){bad++;lastbad=h;if(bad<4)printf("BAD h=%lld s=%lld fits=%d ok=%d got %lld %lld %lld want b=%lld\n",h,s,fits,r.ok,r.h,r.s,r.b,B(C(s)-h));}}}
 printf("%s: levels built %lld, bad %lld, last bad h %lld (h %lld..%lld step %lld)\n",m.c_str(),n,bad,lastbad,h0,h1,step);
 if(!nine&&h0==2)for(ll p:{7905LL,10981LL}){for(int d=0;d<2;d++){bool f;ll s=(p==7905?308:363)+d;R r=build(p,s,false,f);printf("  h=%lld s=%lld ni=%lld b=%lld ok=%d\n",p,r.s,2*p+1-r.s,r.b,r.ok);}}}
