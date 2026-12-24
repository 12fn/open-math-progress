// Program of the AI referee. Added for this page: exit code 1 if a count is not the expected one (lines marked "added").
// usage: own_tree       own_tree 1: planted error, a wrong law for one result       own_tree 2: planted error, the rule turned round
// From the definition: hypotheses = sets of good arms with integer weights;
// recursion over FULL histories (arm,outcome,arm,outcome,...); no state space assumed.
// At every history of positive probability: does EVERY arm with maximal P(good | history) attain the optimal value?
#include <bits/stdc++.h>
using namespace std; typedef __int128 I; typedef long long ll;
int m,X; ll F[4],G[4]; int v[4]; vector<ll> phi; int off; int planted=0;
struct H{int S;I w;};
ll nodes,fails,strictn,tiesn,multi; 
ll expected_bad=0; bool wrong=false; // added

I sec(vector<H>&hs,int u,int n){
  if(n==0){I s=0;for(auto&h:hs)s+=h.w;return s*(I)phi[u+off];}
  I tot=0;for(auto&h:hs)tot+=h.w;
  I val[8],pg[8];
  for(int i=0;i<m;i++){
    pg[i]=0;for(auto&h:hs)if(h.S>>i&1)pg[i]+=h.w;
    val[i]=0;
    for(int x=0;x<X;x++){
      vector<H> g;g.reserve(hs.size());
      for(auto&h:hs){ll l=(h.S>>i&1)?F[x]:G[x]; if(planted==1&&x==0) l=G[x]; if(l&&h.w)g.push_back({h.S,h.w*l});}
      if(!g.empty())val[i]+=sec(g,u+v[x],n-1);
    }
  }
  I best=val[0];for(int i=1;i<m;i++)best=max(best,val[i]);
  if(tot>0){nodes++;I mp=pg[0];
    for(int i=1;i<m;i++)mp=(planted==2)?min(mp,pg[i]):max(mp,pg[i]);
    int c=0;bool allopt=true,bad=false;
    for(int i=0;i<m;i++){if(pg[i]==mp){c++;if(val[i]!=best)bad=true;}else if(val[i]!=best)allopt=false;}
    if(bad)fails++; if(c>1)multi++; if(allopt)tiesn++;else strictn++;}
  return best;
}
// literal enumeration of all strategies (outcome history -> arm), for tiny n
I literal(vector<H>&hs,int n){
  int K=0,p=1;for(int t=0;t<n;t++){K+=p;p*=X;}
  vector<int>st(K,0);I best=0;bool first=true;
  while(true){
    I tot=0;int L=1;for(int t=0;t<n;t++)L*=X;
    for(int c=0;c<L;c++){int y=c;vector<int>o(n);for(int t=0;t<n;t++){o[t]=y%X;y/=X;}
      for(auto&h:hs){I w=h.w;int u=0,base=0,idx=0,sz=1;
        for(int t=0;t<n;t++){int a=st[base+idx];w*=(h.S>>a&1)?F[o[t]]:G[o[t]];u+=v[o[t]];base+=sz;sz*=X;idx=idx*X+o[t];}
        tot+=w*(I)phi[u+off];}}
    if(first||tot>best){best=tot;first=false;}
    int q=0;while(q<K&&++st[q]==m)st[q++]=0;if(q==K)break;}
  return best;}
mt19937_64 rng(20261223);
ll rnd(ll a,ll b){return a+(ll)(rng()%(unsigned long long)(b-a+1));}
int main(int c,char**a){
  planted=c>1?atoi(a[1]):0; ll cases=0,badcases=0,ts=0,tt=0,tn=0,tm=0,lit=0,litbad=0;
  auto run=[&](vector<H>hs,int n,const char*tag){nodes=fails=strictn=tiesn=multi=0;I r=sec(hs,0,n);cases++;tn+=nodes;ts+=strictn;tt+=tiesn;tm+=multi;
    if(n<=(X==2?3:2)&&m<=3){lit++;if(literal(hs,n)!=r)litbad++;}
    if(fails){badcases++;if(badcases<=6)printf("FAIL %s m=%d n=%d F=%lld/%lld G=%lld/%lld fails=%lld\n",tag,m,n,F[1],F[0]+F[1],G[1],G[0]+G[1],fails);}};
  auto flush=[&](const char*t){printf("%-28s cases %lld nodes %lld strict %lld alltie %lld multi-leader %lld bad %lld literal %lld mismatch %lld\n",t,cases,tn,ts,tt,tm,badcases,lit,litbad);fflush(stdout);
    wrong|=!cases||badcases!=expected_bad||litbad; // added
    cases=badcases=ts=tt=tn=tm=lit=litbad=0;};
  // 1. win/lose, both halves, all k
  X=2;v[0]=0;v[1]=1;off=0;
  int nm[9]={0,0,0,7,5,4,3,0,0};
  for(int half=0;half<2;half++){
   for(m=2;m<=6;m++){int NN=m==2?8:nm[m];int reps=m<=4?14:6;
    for(int n=1;n<=NN;n++)for(int rep=0;rep<reps;rep++){
      ll d,ga,be; int ty=rep%7;
      if(ty==0){d=10;ga=rnd(1,10);be=rnd(0,ga);} else if(ty==1){d=100;be=rnd(0,98);ga=be+1;} else if(ty==2){d=50;ga=50;be=rnd(0,49);}
      else if(ty==3){d=50;be=0;ga=rnd(1,50);} else if(ty==4){d=100;ga=rnd(1,4);be=rnd(0,ga);} else if(ty==5){d=100;be=rnd(95,99);ga=rnd(be,100);} else{d=7;ga=rnd(3,7);be=rnd(0,3);}
      F[1]=ga;F[0]=d-ga;G[1]=be;G[0]=d-be;
      vector<H>hs;int sp=rep%5;ll base=rnd(200,1000);
      for(int j=0;j<m;j++){ll w=sp==0?1:sp==1?base+rnd(-1,1):sp==2?rnd(1,1000):sp==3?rnd(0,4):(j?rnd(1,5):1000);
        int S=half?(((1<<m)-1)^(1<<j)):(1<<j); if(w)hs.push_back({S,(I)w});}
      if(hs.empty())hs.push_back({half?((1<<m)-2):1,1});
      for(int k=0;k<=n+1;k++){phi.assign(n+1,0);for(int u=0;u<=n;u++)phi[u]=u>=k;run(hs,n,half?"one bad":"one good");}
    }}
   flush(half?"one bad, win/lose, all k":"one good, win/lose, all k");}
  // 2. general pay-offs, 2 or 3 results, phi random subject to (1.4); one special
  for(int half=0;half<2;half++){
   for(int t=0;t<6000;t++){m=rnd(2,4);X=rnd(2,3);int n=rnd(1,X==3?(m==4?3:4):(m==4?4:5));ll d=rnd(3,12);
    bool ok=false;int lo=0,hi=0;
    for(int tr=0;tr<4000&&!ok;tr++){ll x1=rnd(0,d),y1=rnd(0,d);if(X==2){F[1]=x1;F[0]=d-x1;G[1]=y1;G[0]=d-y1;}
      else{ll x2=rnd(0,d-x1),y2=rnd(0,d-y1);F[0]=x1;F[1]=x2;F[2]=d-x1-x2;G[0]=y1;G[1]=y2;G[2]=d-y1-y2;}
      for(int x=0;x<X;x++)v[x]=rnd(-1,2); lo=*min_element(v,v+X);hi=*max_element(v,v+X);
      off=max(0,-lo*n);int mxs=off+max(0,hi*n);phi.assign(mxs+1,0);for(auto&p:phi)p=rnd(-3,3);
      ok=true;
      for(int s=0;s<n&&ok;s++){ // funds reachable with s plays (superset): all u between
        set<int>R={0};for(int q=0;q<s;q++){set<int>R2;for(int r:R)for(int x=0;x<X;x++)R2.insert(r+v[x]);R=R2;}
        for(int u:R){ll e=0;for(int x=0;x<X;x++)e+=(F[x]-G[x])*phi[u+v[x]+off];if(e<0)ok=false;}}}
    if(!ok)continue;
    vector<H>hs;for(int j=0;j<m;j++){ll w=rnd(0,1)?rnd(1,30):rnd(1,3);hs.push_back({half?(((1<<m)-1)^(1<<j)):(1<<j),(I)w});}
    run(hs,n,"general");}
   flush(half?"one bad, general phi":"one good, general phi");}
  // 3. prior c_|S| prod w_j (w_j=p_j/q_j), win/lose + general c incl zeros
  X=2;v[0]=0;v[1]=1;off=0;
  for(int t=0;t<3000;t++){m=rnd(2,4);int n=rnd(1,m==4?4:5);ll d=rnd(2,12);ll ga=rnd(1,d),be=rnd(0,ga);F[1]=ga;F[0]=d-ga;G[1]=be;G[0]=d-be;
    ll cc[6];for(int r=0;r<=m;r++)cc[r]=t%3==0?1:rnd(0,3);if(t%3==2){int r0=rnd(0,m);for(int r=0;r<=m;r++)cc[r]=r==r0;}
    ll p[5];int dd=rnd(2,9);for(int j=0;j<m;j++)p[j]=t%5==0?rnd(0,dd):rnd(1,dd-1);
    vector<H>hs;for(int S=0;S<1<<m;S++){I w=cc[__builtin_popcount(S)];for(int j=0;j<m;j++)w*=(S>>j&1)?p[j]:dd-p[j];if(w)hs.push_back({S,w});}
    if(hs.empty())continue;int k=rnd(0,n+1);phi.assign(n+1,0);for(int u=0;u<=n;u++)phi[u]=u>=k;run(hs,n,"prior P");}
  flush("prior c_|S| prod");
  // 4. arbitrary prior on pairs, 4 arms: should fail sometimes
  expected_bad=78; // added
  for(int t=0;t<3000;t++){m=4;int n=rnd(1,4);ll d=rnd(2,12);ll ga=rnd(1,d),be=rnd(0,ga);F[1]=ga;F[0]=d-ga;G[1]=be;G[0]=d-be;
    vector<H>hs;for(int S=0;S<16;S++)if(__builtin_popcount(S)==2){ll w=rnd(0,5);if(w)hs.push_back({S,(I)w});}
    if(hs.empty())continue;int k=rnd(1,n);phi.assign(n+1,0);for(int u=0;u<=n;u++)phi[u]=u>=k;run(hs,n,"any pair prior");}
  flush("arbitrary pair prior");
  puts(wrong?"UNEXPECTED COUNT":"counts as expected"); return wrong; // added
}
