// Program of the AI referee. Added for this page: exit code 1 on a failure (lines marked "added").
// usage: own_regret ROUNDS
// Referee's own check of Mono_n and Cross_n, and what happens outside their hypotheses. Exact integers.
// prior weight of set S of good arms: c_|S| prod_{S} w_j (w = odds, integers). R_n(i;w) = V_{n+1} - U^i_n.
#include <bits/stdc++.h>
using namespace std; typedef __int128 I; typedef long long ll; typedef vector<ll> W;
int m; ll F[2],G[2],c[8]; vector<ll> phi;
typedef vector<pair<int,I>> P;
P upd(const P&p,int i,int x){P q;for(auto&h:p){ll l=(h.first>>i&1)?F[x]:G[x];if(l)q.push_back({h.first,h.second*l});}return q;}
I V(const P&p,int u,int n){if(p.empty())return 0;if(!n){I s=0;for(auto&h:p)s+=h.second;return s*(I)phi[u];}
  I b=0;for(int i=0;i<m;i++){I s=V(upd(p,i,0),u,n-1)+V(upd(p,i,1),u+1,n-1);if(!i||s>b)b=s;}return b;}
P mk(const W&w){P p;for(int S=0;S<1<<m;S++){I x=c[__builtin_popcount(S)];for(int j=0;j<m;j++)if(S>>j&1)x*=w[j];if(x)p.push_back({S,x});}return p;}
I R(int n,const W&w){P p=mk(w);return V(p,0,n+1)-(V(upd(p,0,0),0,n)+V(upd(p,0,1),1,n));} // own arm = 0
mt19937_64 g(77);ll rnd(ll a,ll b){return a+(ll)(g()%(unsigned long long)(b-a+1));}
string s(I x){return to_string((double)x);}
int main(int ac,char**av){int N=ac>1?atoi(av[1]):4000;
 ll wrong=0,outside=0; // added
 if(N<100){puts("at least 100 rounds");return 64;} // added
 const char*nm[]={"hyp kept","A<=B' dropped","A'<=B dropped","T<=B' dropped"};
 for(int prior=0;prior<3;prior++)for(int n=0;n<=3;n++){ll cnt[4]={},bad[4]={},str[4]={},mc=0,mb=0,rc=0,rb=0;string ex[4];
  for(int t=0;t<N;t++){m=rnd(3,4);ll d=rnd(2,9),a=rnd(1,d),b=rnd(0,a);F[1]=a;F[0]=d-a;G[1]=b;G[0]=d-b;
   for(int r=0;r<=m;r++)c[r]=prior==0?r==1:prior==1?r==m-1:rnd(0,2);
   phi.assign(n+2,0);if(t&1){int k=rnd(1,n+1);for(int u=0;u<=n+1;u++)phi[u]=u>=k;}else for(int u=1;u<=n+1;u++)phi[u]=phi[u-1]+rnd(0,3);
   W w(m),w2(m);for(auto&x:w)x=rnd(0,12);w2=w;w2[0]=rnd(0,w[0]);for(int j=1;j<m;j++)w2[j]+=rnd(0,4)*rnd(0,1);
   mc++;if(R(n,w)>R(n,w2))mb++;
   if(w[0]==*max_element(w.begin(),w.end())){rc++;if(R(n,w)!=0)rb++;}
   for(int z=0;z<4;z++)for(int tr=0;tr<200;tr++){ll AA=rnd(0,10),B=rnd(0,10),A2=rnd(0,10),B2=rnd(0,10);W T1(m-2),T2(m-2);int mx=0;for(int j=0;j<m-2;j++){T1[j]=rnd(0,10);T2[j]=T1[j]+rnd(0,5);mx=max<ll>(mx,T2[j]);}
     bool h1=AA<=B2,h2=A2<=B,h3=mx<=B2; bool ok=z==0?(h1&&h2&&h3):z==1?(!h1&&h2&&h3):z==2?(h1&&!h2&&h3):(h1&&h2&&!h3);
     if(!ok)continue; auto q=[&](ll o,ll r,W&T){W v={o,r};v.insert(v.end(),T.begin(),T.end());return R(n,v);};
     I d1=q(AA,B,T1)-q(B2,A2,T1),d2=q(AA,B,T2)-q(B2,A2,T2);cnt[z]++;if(d2!=d1)str[z]++;
     if(d1>d2){bad[z]++;if(ex[z].empty()){ostringstream o;o<<"m="<<m<<" F="<<a<<"/"<<d<<" G="<<b<<"/"<<d<<" A="<<AA<<" B="<<B<<" A'="<<A2<<" B'="<<B2<<" T=";for(auto x:T1)o<<x<<",";o<<"->";for(auto x:T2)o<<x<<",";o<<" phi=";for(auto x:phi)o<<x<<",";ex[z]=o.str();}}
     break;}}
  printf("prior %s n=%d | Rule %lld bad %lld | Mono %lld bad %lld",prior==0?"one good":prior==1?"one bad":"general c",n,rc,rb,mc,mb);
  for(int z=0;z<4;z++)printf(" | %s: %lld nonconst %lld bad %lld",nm[z],cnt[z],str[z],bad[z]);puts("");
  wrong+=rb+mb+bad[0]; wrong+=!rc||!mc||!cnt[0]; outside+=bad[3]; // added
  if(n==1&&prior!=2)for(int z=0;z<4;z++)if(bad[z])printf("   e.g. %s: %s\n",nm[z],ex[z].c_str());}
 wrong+=!outside; puts(wrong?"FAILURE":"no failure inside the hypotheses; failures outside, as expected"); return wrong!=0; // added
}
