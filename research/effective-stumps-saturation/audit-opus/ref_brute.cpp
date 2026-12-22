// Referee's own code. Shares nothing with the author's Python.
// Convention T straight from the source: every cut between adjacent opposite labels,
// BOTH polarities, no constants, dedupe, keep inclusion-minimal sets.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 U; typedef unsigned long long u64;
static int pc(U x){return __builtin_popcountll((u64)x)+__builtin_popcountll((u64)(x>>64));}
struct H{size_t operator()(const U&x)const{u64 a=(u64)x,b=(u64)(x>>64);a^=b*0x9E3779B97F4A7C15ULL;a^=a>>31;a*=0xD6E8FEB86659FD93ULL;return a^(a>>32);}};
int M,P; int FULL; vector<U> sup; // sup[E]=strict supersets
U upc(U f){U r=0;for(int e=0;e<=FULL;e++)if(f>>e&1)r|=sup[e];return r;}
void setup(int m,int p){if(m>7){puts("m<=7 only: 128-bit family masks");exit(2);}M=m;P=p;FULL=(1<<m)-1;sup.assign(FULL+1,0);
 for(int a=0;a<=FULL;a++)for(int b=0;b<=FULL;b++)if(a!=b&&(a&b)==a)sup[a]|=(U)1<<b;}
// raw error family (both polarities) of an order; points < p are positive
U rawfam(const vector<int>&o){U r=0;for(int k=1;k<M;k++){bool l=o[k-1]<P,q=o[k]<P;if(l==q)continue;
  int e1=0,e2=0;for(int i=0;i<M;i++){bool pos=o[i]<P;bool pred1=i<k; if(pred1!=pos)e1|=1<<o[i]; if((!pred1)!=pos)e2|=1<<o[i];}
  r|=(U)1<<e1;r|=(U)1<<e2;}return r;}
struct Gen{U raw,mn,up;};
vector<Gen> gens(){set<pair<u64,u64>> s;vector<Gen>g;vector<int>o(M);iota(o.begin(),o.end(),0);
 do{U r=rawfam(o);if(s.insert({(u64)(r>>64),(u64)r}).second){U c=upc(r);g.push_back({r,r&~c,c});}}while(next_permutation(o.begin(),o.end()));return g;}
// ---- the claimed recurrence, reimplemented from proof.md text ----
struct Mod{int nE;vector<int>E;vector<int>S;vector<vector<int>>adj;/*vertices 2*E+c*/int s,z;vector<int>ord;
 void init(){int pos=(1<<P)-1,neg=FULL^pos;E.clear();for(int e=0;e<=FULL;e++)if((e&pos)!=pos&&(e&neg)!=neg)E.push_back(e);
  nE=E.size();int V=2*nE;s=V;z=V+1;S.assign(V+2,0);adj.assign(V+2,{});
  int cl[2]={pos,neg};for(int i=0;i<nE;i++)for(int c=0;c<2;c++)S[2*i+c]=E[i]^cl[c];S[s]=0;S[z]=FULL;
  for(int v=0;v<V;v++){int c=v&1;if(!(S[v]&~cl[c]))adj[s].push_back(v);if(!((FULL^S[v])&~cl[1-c]))adj[v].push_back(z);
   for(int w=0;w<V;w++)if((w&1)!=c&&(S[v]&S[w])==S[v]&&S[v]!=S[w]&&!((S[w]&~S[v])&~cl[1-c]))adj[v].push_back(w);}
  ord.resize(V+2);iota(ord.begin(),ord.end(),0);
  stable_sort(ord.begin(),ord.end(),[&](int a,int b){auto k=[&](int v){return v==s?-1:v==z?1000:__builtin_popcount(S[v]);};return k(a)>k(b);});}
 // blossom
 int n;vector<vector<char>>g;vector<int>mt,par,base,q;vector<char>used,bl;
 int lca(int a,int b){vector<char>u(n,0);for(;;){a=base[a];u[a]=1;if(mt[a]<0)break;a=par[mt[a]];}for(;;){b=base[b];if(u[b])return b;b=par[mt[b]];}}
 void mark(int v,int b,int c){while(base[v]!=b){bl[base[v]]=bl[base[mt[v]]]=1;par[v]=c;c=mt[v];v=par[mt[v]];}}
 int fp(int r){used.assign(n,0);par.assign(n,-1);base.resize(n);iota(base.begin(),base.end(),0);used[r]=1;q.assign(1,r);
  for(size_t h=0;h<q.size();h++){int v=q[h];for(int to=0;to<n;to++)if(g[v][to]){if(base[v]==base[to]||mt[v]==to)continue;
   if(to==r||(mt[to]>=0&&par[mt[to]]>=0)){int c=lca(v,to);bl.assign(n,0);mark(v,c,to);mark(to,c,v);
     for(int i=0;i<n;i++)if(bl[base[i]]){base[i]=c;if(!used[i]){used[i]=1;q.push_back(i);}}}
   else if(par[to]<0){par[to]=v;if(mt[to]<0)return to;to=to;used[mt[to]]=1;q.push_back(mt[to]);}}}return -1;}
 int maxm(){mt.assign(n,-1);for(int i=0;i<n;i++)if(mt[i]<0){int v=fp(i);while(v>=0){int pv=par[v],pp=mt[pv];mt[v]=pv;mt[pv]=v;v=pp;}}int c=0;for(int x:mt)c+=x>=0;return c/2;}
 // h(F,L): F index list, L as bool per index. returns 999 if infeasible
 int h(const vector<int>&F,const vector<char>&L){int V=2*nE;static thread_local vector<bitset<260>>R;R.assign(V+2,{});
  for(int v:ord){if(v<V&&!L[v/2])continue;if(v!=z)for(int w:adj[v])if(w>=V||L[w/2]){R[v]|=R[w];}R[v][v]=1;}
  n=2*F.size();g.assign(n,vector<char>(n,0));
  for(int i:F)for(int c=0;c<2;c++)if(!R[s][2*i+c]||!R[2*i+c][z])return 999;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i/2!=j/2){int u=2*F[i/2]+(i&1),v=2*F[j/2]+(j&1);g[i][j]=R[u][v^1];}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(g[i][j]!=g[j][i]){puts("ASYM");exit(1);}
  return (int)F.size()-maxm();}
 vector<char> Lplus(const vector<int>&F){vector<char>L(nE,1);for(int i=0;i<nE;i++)for(int a:F)if(E[i]!=E[a]&&(E[i]&E[a])==E[i])L[i]=0;return L;}
 vector<char> Leq(const vector<int>&F){vector<char>L(nE,0);for(int i=0;i<nE;i++)for(int a:F)if((E[i]&E[a])==E[a])L[i]=1;return L;}
};
// brute minimal number of orders covering bit-targets
int mincover(U need,vector<U>c){ // c restricted to need
 sort(c.begin(),c.end(),[](U a,U b){return pc(a)>pc(b);});c.erase(unique(c.begin(),c.end()),c.end());
 {vector<U>k;for(U x:c){bool d=false;for(U y:k)if((x&y)==x){d=true;break;}if(!d&&x)k.push_back(x);}c=k;}
 U all=0;for(U x:c)all|=x;if((all&need)!=need)return 999;
 int mx=pc(c[0]);
 for(int k=1;;k++){function<bool(U,int)>go=[&](U r,int left)->bool{if(!r)return true;if(pc(r)>left*mx)return false;
   int e=0,bc=1<<30;for(int i=0;i<128;i++)if(r>>i&1){int t=0;for(U x:c)t+=(int)(x>>i&1);if(t<bc){bc=t;e=i;}}
   for(U x:c)if(x>>e&1)if(go(r&~x,left-1))return true;return false;};if(go(need,k))return k;}}
int main(int ac,char**av){string mode=av[1];
 if(mode=="curves"){int m=atoi(av[2]);map<int,int>tot;int maxd=0;vector<vector<int>>cur;
  for(int p=1;p<=m/2;p++){setup(m,p);auto g=gens();unordered_map<U,int,H>seen;vector<U>q{0};seen[0]=0;map<int,int>best;
   for(size_t i=0;i<q.size();i++){U a=q[i];int d=seen[a];best[d]=max(best[d],pc(a));U ua=upc(a);for(auto&x:g){U n=(a|x.mn)&~(ua|x.up);if(seen.emplace(n,d+1).second)q.push_back(n);}}
   // note: min(A u F) associative, so state = current pruned family. Depth<=d since repeats allowed
   vector<int>c;int b=0;for(auto&[d,v]:best)if(d){b=max(b,v);c.push_back(b);}cur.push_back(c);
   printf("m=%d p=%d generators=%zu states=%zu  best size by d:",m,p,g.size(),q.size());for(int v:c)printf(" %d",v);puts("");maxd=max(maxd,(int)c.size());}
  printf("Q_T(%d,d):",m);for(int d=0;d<maxd;d++){int b=0;for(auto&c:cur)b=max(b,c[min(d,(int)c.size()-1)]);printf(" %d",b);}puts("");}
 if(mode=="rec"){int m=atoi(av[2]);map<int,int>best;vector<map<int,int>>pp;for(int p=1;p<=m/2;p++){setup(m,p);Mod K;K.init();long cnt=0,feas=0;map<int,int>b;
   vector<int>F;function<void(int)>go=[&](int from){for(int i=from;i<K.nE;i++){bool ok=true;for(int a:F){int x=K.E[a]&K.E[i];if(x==K.E[a]||x==K.E[i]){ok=false;break;}}if(!ok)continue;
      F.push_back(i);cnt++;int h=K.h(F,K.Lplus(F));if(h<999){feas++;b[h]=max(b[h],(int)F.size());go(i+1);}F.pop_back();}};go(0);
   printf("m=%d p=%d requests=%ld feasible=%ld largest by cost:",m,p,cnt,feas);int r=0;for(auto&[h,v]:b){r=max(r,v);printf(" %d:%d",h,r);}puts("");fflush(stdout);}}
 if(mode=="match"){ // matching theorem vs exact set cover by raw orders
  int m=atoi(av[2]);int lim=atoi(av[3]);int maxF=atoi(av[4]);mt19937 rng(atoi(av[5]));
  for(int p=1;p<=m/2;p++){setup(m,p);auto g=gens();Mod K;K.init();long n=0,inf=0,bad=0;map<int,int>hist;
   auto test=[&](const vector<int>&F){U need=0;for(int i:F)need|=(U)1<<K.E[i];U subs=0,supf=need|upc(need);
     for(int e=0;e<=FULL;e++)if(sup[e]&need)subs|=(U)1<<e;
     for(int mode=0;mode<2;mode++){vector<U>c;for(auto&x:g){if(mode==0?(bool)(x.raw&subs):(bool)(x.raw&~supf))continue;if(x.raw&need)c.push_back(x.raw&need);}
      int br=c.empty()?999:mincover(need,c);int h=K.h(F,mode==0?K.Lplus(F):K.Leq(F));n++;if(h==999)inf++;else hist[(int)F.size()-h]++;if(br!=h){bad++;if(bad<5){printf("MISMATCH m=%d p=%d mode=%d brute=%d formula=%d F:",m,p,mode,br,h);for(int i:F)printf(" %d",K.E[i]);puts("");}}}};
   if(lim==0){vector<int>F;function<void(int)>go=[&](int from){for(int i=from;i<K.nE;i++){bool ok=true;for(int a:F){int x=K.E[a]&K.E[i];if(x==K.E[a]||x==K.E[i])ok=false;}if(!ok)continue;F.push_back(i);test(F);if((int)F.size()<maxF)go(i+1);F.pop_back();}};go(0);}
   else for(int t=0;t<lim;t++){ // half: subfamilies of real outputs, half: random antichains
     vector<int>F;if(t%2){U st=0;int k=1+rng()%maxF;for(int j=0;j<k;j++){auto&x=g[rng()%g.size()];st|=x.raw;}st&=~upc(st);for(int i=0;i<K.nE;i++)if(st>>K.E[i]&1&&rng()%4)F.push_back(i);}
     else{vector<int>pm(K.nE);iota(pm.begin(),pm.end(),0);shuffle(pm.begin(),pm.end(),rng);int k=1+rng()%maxF;for(int i:pm){bool ok=true;for(int a:F){int x=K.E[a]&K.E[i];if(x==K.E[a]||x==K.E[i])ok=false;}if(ok)F.push_back(i);if((int)F.size()==k)break;}}
     if(F.empty()||(int)F.size()>maxF)continue;test(F);}
   printf("m=%d p=%d tests=%ld infeasible=%ld mismatches=%ld matching-size histogram:",m,p,n,inf,bad);for(auto&[a,b]:hist)printf(" %d:%d",a,b);puts("");fflush(stdout);}}
 if(mode=="three"){int m=atoi(av[2]);int dmax=atoi(av[3]);vector<int>best(4,0);for(int p=1;p<=m/2;p++){setup(m,p);auto g=gens();
   // first feature up to within-class renaming: one representative per label word
   vector<Gen>f;for(int w=0;w<=FULL;w++)if(__builtin_popcount(w)==p){vector<int>o;int a=0,b=p;for(int i=0;i<m;i++)o.push_back((w>>i&1)?a++:b++);U r=rawfam(o);U c=upc(r);f.push_back({r,r&~c,c});}
   vector<int>b(4,0);for(auto&x:f){b[1]=max(b[1],pc(x.mn));for(size_t i=0;i<g.size();i++){U a=x.mn|g[i].mn,u=x.up|g[i].up;b[2]=max(b[2],pc(a&~u));if(dmax>2){for(size_t j=i;j<g.size();j++){int c=pc((a|g[j].mn)&~(u|g[j].up));if(c>b[3])b[3]=c;}}}}
   printf("m=%d p=%d gens=%zu d=1..%d: %d %d %d\n",m,p,g.size(),dmax,b[1],b[2],b[3]);fflush(stdout);for(int i=1;i<4;i++)best[i]=max(best[i],b[i]);}
  printf("Q_T(%d,1..%d) = %d %d %d\n",m,dmax,best[1],best[2],best[3]);}
}
