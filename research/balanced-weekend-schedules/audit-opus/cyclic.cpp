// Audit: my own implementation of the Section 4 cyclic construction, written from proof.md only.
// usage: cyclic R s K full        q = 8R - s, s groups of size 7 (0<=s<=15), K reserve offsets
//  full=1: build all slots, both halves, then validate the finished schedule from the definition only.
//  full=0: rounds only (Sections 4.2, 4.3), no storage; every cross and same-side edge tracked for repeats.
// Rules that the proof guarantees only for K=512 (distinct groups per slot, one duty per round, no repeated group
// per round) are tried first; each fallback is counted and printed. Freshness/state rules are never relaxed.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int R,s,K,full,q,h,m; vector<vector<int>> G; vector<int> grp,idx,F; 
struct Bits{int n;size_t w;vector<u64>b;void init(int N){n=N;w=(N+63)/64;b.assign(w*N,0);}bool get(int i,int j)const{return b[i*w+j/64]>>(j%64)&1;}
 bool set(int i,int j){u64&x=b[i*w+j/64];u64 k=1ull<<(j%64);bool o=x&k;x|=k;return !o;}};
Bits cr,same; // cr(x,y): positive x v negative y played; same(x,y) played inside a side
[[noreturn]] void die(const char*s){printf("FAIL: %s\n",s);exit(1);}
vector<vector<short>> O1,O2; // O[t][team], teams x (positive), q+x (negative)
vector<vector<char>> stA; // state after switch at slot t; before-state = stA[t-1]
void put(vector<vector<short>>&O,int t,int a,int b){ if(O[t][a]!=-1||O[t][b]!=-1)die("team busy");O[t][a]=b;O[t][b]=a;}
void cross(int t,int x,int y,int t2){ if(!cr.set(x,y))die("cross repeat"); if(full){put(O1,t,x,q+y);put(O2,t2,x,q+y);} }
void inside(int t,int x,int y){ bool a=same.set(x,y),b=same.set(y,x); if(!a||!b)die("side repeat"); if(full)for(auto*O:{&O1,&O2}){put(*O,t,x,y);put(*O,t,q+x,q+y);} }
// perfect matching L->Rr avoiding bad(l,r); adjacency lists of bitsets
bool match(const vector<vector<u64>>&adj,int n,vector<int>&ml){ // Kuhn+BFS with bitsets (Hopcroft-Karp style greedy start)
  int w=(n+63)/64;ml.assign(n,-1);vector<int>mr(n,-1);vector<u64>freeR(w,0);for(int j=0;j<n;j++)freeR[j/64]|=1ull<<(j%64);
  for(int i=0;i<n;i++)for(int k=0;k<w;k++)if(u64 x=adj[i][k]&freeR[k]){int j=k*64+__builtin_ctzll(x);ml[i]=j;mr[j]=i;freeR[k]&=~(1ull<<(j%64));break;}
  vector<int> par(n);vector<u64> un(w);
  for(int i=0;i<n;i++)if(ml[i]<0){for(int j=0;j<n;j++)if(!(j%64))un[j/64]=0;for(int j=0;j<n;j++)un[j/64]|=1ull<<(j%64);
    vector<int>Q{i};int end=-1;for(size_t c=0;c<Q.size()&&end<0;c++){int u=Q[c];
      for(int k=0;k<w&&end<0;k++)if(u64 x=adj[u][k]&freeR[k]){end=k*64+__builtin_ctzll(x);par[end]=u;}
      if(end>=0)break;
      for(int k=0;k<w;k++){u64 x=adj[u][k]&un[k];un[k]&=~x;for(;x;x&=x-1){int j=k*64+__builtin_ctzll(x);par[j]=u;Q.push_back(mr[j]);}}}
    if(end<0)return false;freeR[end/64]&=~(1ull<<(end%64));
    for(int j=end;;){int u=par[j],nx=ml[u];ml[u]=j;mr[j]=u;if(u==i)break;j=nx;}}
  return true;}
mt19937 rng(7);
bool crossPM(int t,const vector<int>&V,bool randomize=true){ // mirrored cross matching between two copies of label set V
  int n=V.size();if(!n)return true;vector<int>P=V,Q=V;if(randomize){shuffle(P.begin(),P.end(),rng);shuffle(Q.begin(),Q.end(),rng);}int w=(n+63)/64;vector<vector<u64>>a(n,vector<u64>(w,0));
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!cr.get(P[i],Q[j]))a[i][j/64]|=1ull<<(j%64);
  vector<int>ml;if(!match(a,n,ml))return false;for(int i=0;i<n;i++)cross(t,P[i],Q[ml[i]],t);return true;}
vector<pair<int,int>> matchingOf(const vector<int>&V){int n=V.size();vector<int>P=V,Q=V;shuffle(P.begin(),P.end(),rng);shuffle(Q.begin(),Q.end(),rng);int w=(n+63)/64;vector<vector<u64>>a(n,vector<u64>(w,0));
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!cr.get(P[i],Q[j]))a[i][j/64]|=1ull<<(j%64);vector<int>ml;if(!match(a,n,ml))die("swap matching");vector<pair<int,int>>r;for(int i=0;i<n;i++){r.push_back({P[i],Q[ml[i]]});if(!cr.set(P[i],Q[ml[i]]))die("repeat");}return r;}
int main(int c,char**v){R=atoi(v[1]);s=atoi(v[2]);K=atoi(v[3]);full=atoi(v[4]);h=(R-1)/2;q=8*R-s;m=2*q-1;if(2*q>32000)full=0;if(R%2==0)die("R odd");
 if(!(8*R>=q&&8*(R-2)<q))die("R not least odd");
 // Sidon offsets below h
 if(K<=16){set<int>D;for(int d=1;(int)F.size()<K&&d<h;d++){bool ok=true;for(int f:F)if(D.count(d-f)){ok=false;break;}if(ok){vector<int>N;for(int f:F)N.push_back(d-f);sort(N.begin(),N.end());if(adjacent_find(N.begin(),N.end())!=N.end())continue;D.insert(N.begin(),N.end());F.push_back(d);}}}
 else{ // Erdos-Turan 2pk+(k^2 mod p), p prime >= K
   int p=K;auto pr=[](int x){for(int i=2;i*i<=x;i++)if(x%i==0)return false;return x>1;};while(!pr(p))p++;for(int k=0;k<K;k++)F.push_back(2*p*k+(long)k*k%p+1);}
 if((int)F.size()<K||F.back()>=h)die("offsets do not fit"); {set<int>D;for(int a:F)for(int b:F)if(a!=b&&!D.insert(((a-b)%R+R)%R).second)die("differences");}
 // groups; scatter the small ones
 G.resize(R);vector<char>small(R,0);for(int i=0;i<s;i++)small[(long)i*R/max(s,1)]=1;grp.resize(q);idx.resize(q);int z=0;for(int g=0;g<R;g++)for(int i=0;i<8-small[g];i++){grp[z]=g;idx[z]=i;G[g].push_back(z++);}if(z!=q)die("size");
 cr.init(q);same.init(q);int S0=8*R+4;if(S0>m)die("too many slots");
 if(full){O1.assign(m+1,vector<short>(2*q,-1));O2=O1;} stA.assign(full?m+2:0,vector<char>(q,0));
 auto on=[&](int t,int g){int d=((g-t)%R+R)%R;return d>=1&&d<=h;};
 if(full){for(int t=1;t<=2;t++)for(int x=0;x<q;x++)stA[t][x]=on(0,grp[x]);for(int r=0;r<R;r++)for(int k=0;k<8;k++)for(int x=0;x<q;x++)stA[3+8*r+k][x]=on(r,grp[x]);}
 // 4.1/4.2: intervals per group. slot -> shift reserved
 auto shift=[&](int g,int sh){vector<pair<int,int>>e;int n=G[g].size();for(int i=0;i<n;i++)e.push_back({G[g][i],G[g][(i+sh)%n]});return e;};
 int cl=8*R+3;double avgon=0;
 for(int g=0;g<R;g++){ vector<array<int,2>> iv; // on intervals {l,r} in slots
   int leave=(g>=1)?3+8*g:-1, et=((g-h)%R+R)%R, enter=et>=1?3+8*et:-1; bool init=on(0,g);
   if(init){ iv.push_back({1,leave}); if(enter>leave)iv.push_back({enter,cl}); }
   else { if(enter<0)die("enter"); if(leave>enter)iv.push_back({enter,leave});else iv.push_back({enter,cl}); }
   map<int,int> sh;sh[1]=0;sh[2]=1;sh[cl]=2;sh[cl+1]=3;int nx=4;map<int,int>to;for(auto&I:iv){for(int e:I)if(!sh.count(e))sh[e]=nx++;to[I[0]]=I[1];to[I[1]]=I[0];avgon+=(double)(I[1]-I[0])*G[g].size();}
   if(nx>6)die("more than six reservations");
   for(auto&[t,k]:sh)for(auto&[x,y]:shift(g,k))cross(t,x,y,to.count(t)?to[t]:t);
 }
 // 4.2 same-side games
 vector<char> isF(h+1,0);for(int f:F)isF[f]=1; 
 vector<vector<vector<int>>> Free(8*R); // per slot two states: free labels that are exceptional
 long holes=0;size_t maxex=0;
 for(int t=0;t<R;t++){ vector<vector<int>> ex(16);
   for(int d=1;d<h;d++)if(!isF[d]){int g=(t+d)%R,g2=((t-d)%R+R)%R;const auto&A=G[g],&B=G[g2];for(int k=0;k<8;k++)for(int i=0;i<8;i++){int j=(i+k)%8;bool a=i<(int)A.size(),b=j<(int)B.size();if(a&&b)inside(3+8*t+k,A[i],B[j]);else if(a){ex[2*k+1].push_back(A[i]);holes++;}else if(b){ex[2*k].push_back(B[j]);holes++;}}}
   for(int k=0;k<8;k++){ if(!(k==0&&t>=1)){for(int x:G[t])ex[2*k].push_back(x);for(int x:G[(t+h)%R])ex[2*k+1].push_back(x);} for(int x:G[((t-h)%R+R)%R])ex[2*k].push_back(x);
     Free[8*t+k]={ex[2*k],ex[2*k+1]};maxex=max({maxex,ex[2*k].size(),ex[2*k+1].size()}); } }
 if(maxex>39)die("more than 39 exceptional");{vector<int>cnt(q,0);for(auto&a:Free)for(auto&b:a)for(int x:b)cnt[x]++;int mx=*max_element(cnt.begin(),cnt.end());printf("max exceptional per slot/state %zu, per label total %d (bound 39)\n",maxex,mx);if(mx>39)die("label exceptional >39");}
 // 4.3 stage 1
 vector<array<array<vector<char>,2>,1>> dummy; long relax1a=0,relax1b=0,relax2=0,ms=0; 
 vector<vector<int>> dutyUsed(8*R*4); // [slot][state][dir] reserve labels removed ; dir0: positive exceptional v negative reserve
 for(int t=0;t<R;t++){ vector<int> duty[2]={vector<int>(q,0),vector<int>(q,0)}; 
   for(int k=0;k<8;k++)for(int st=0;st<2;st++){ vector<int> res;for(int f:F){int g=st?(t+f)%R:((t-f)%R+R)%R;for(int x:G[g])res.push_back(x);}
     for(int dir=0;dir<2;dir++){ set<int> gu;auto&du=dutyUsed[(8*t+k)*4+st*2+dir]; shuffle(res.begin(),res.end(),rng);
       for(int x:Free[8*t+k][st]){ int pick=-1; for(int lev=0;lev<3&&pick<0;lev++){ for(int y:res){ if(lev==0&&gu.count(grp[y]))continue; if(lev<=1&&duty[dir][y])continue; if(find(du.begin(),du.end(),y)!=du.end())continue; if(dir==0?cr.get(x,y):cr.get(y,x))continue; pick=y;break;} if(pick>=0){relax1a+=lev==1;relax1b+=lev==2;} }
         if(pick<0)die("stage 1 stuck"); gu.insert(grp[pick]);duty[dir][pick]++;du.push_back(pick); if(dir==0)cross(3+8*t+k,x,pick,3+8*t+k);else cross(3+8*t+k,pick,x,3+8*t+k); } } } }
 // stage 2
 int minN=1<<30;double maxforb=0; vector<unsigned short> dummy2;
 for(int t=0;t<R;t++){ for(int st=0;st<2;st++){ vector<int> gs;for(int f:F)gs.push_back(st?(t+f)%R:((t-f)%R+R)%R); map<int,int> loc;for(int i=0;i<K;i++)loc[gs[i]]=i;
   // faced[side][label] = set of group locals
   map<int,vector<char>> fp,fn;for(int g:gs)for(int x:G[g]){fp[x]=vector<char>(K,0);fn[x]=fp[x];}
   for(int k=0;k<8;k++){ vector<char> bp(q,0),bn(q,0); // busy
     vector<int>P,Q;{auto&d0=dutyUsed[(8*t+k)*4+st*2];auto&d1=dutyUsed[(8*t+k)*4+st*2+1];for(int g:gs)for(int x:G[g]){if(find(d1.begin(),d1.end(),x)==d1.end())P.push_back(x);if(find(d0.begin(),d0.end(),x)==d0.end())Q.push_back(x);}}
     int n=P.size();if(n!=(int)Q.size())die("unequal");minN=min(minN,n);shuffle(P.begin(),P.end(),rng);shuffle(Q.begin(),Q.end(),rng);int w=(n+63)/64;vector<int>ml;bool ok=false;
     for(int lev=0;lev<2&&!ok;lev++){vector<vector<u64>>a(n,vector<u64>(w,0));for(int i=0;i<n;i++){int deg=0;for(int j=0;j<n;j++){int x=P[i],y=Q[j];if(cr.get(x,y))continue;if(lev==0&&(grp[x]==grp[y]||fp[x][loc[grp[y]]]||fn[y][loc[grp[x]]]))continue;a[i][j/64]|=1ull<<(j%64);deg++;}if(lev==0)maxforb=max(maxforb,(n-deg)/(double)n);}
       ok=match(a,n,ml);if(!ok&&lev==0)relax2++;}
     if(!ok)die("stage 2 stuck");ms++;for(int i=0;i<n;i++){int x=P[i],y=Q[ml[i]];cross(3+8*t+k,x,y,3+8*t+k);fp[x][loc[grp[y]]]=1;fn[y][loc[grp[x]]]=1;}
   } } }
 printf("R=%d K=%d s=%d q=%d n=%d maxoffset=%d rounds done: stage1 relaxations group %ld duty %ld; stage2 matchings %ld, group rule relaxed %ld, min part %d, worst forbidden fraction %.2f\n",R,K,s,q,2*q,F.back(),relax1a,relax1b,ms,relax2,minN,maxforb);fflush(stdout);
 if(!full){puts("rounds OK (no cross or side repeat)");return 0;}
 // 4.4
 vector<vector<pair<int,int>>> col;int Delta=0;{vector<vector<char>>uc;vector<vector<int>>at(q);int ncol=0;vector<vector<char>>has(q);for(int x=0;x<q;x++)has[x].assign(1,0);
   vector<int>deg(q,0);for(int x=0;x<q;x++)for(int y=x+1;y<q;y++)if(!same.get(x,y)){deg[x]++;deg[y]++;int k=0;for(;;k++){if(k<(int)has[x].size()&&has[x][k])continue;if(k<(int)has[y].size()&&has[y][k])continue;break;}for(int z:{x,y}){if((int)has[z].size()<=k)has[z].resize(k+1,0);has[z][k]=1;}if(k>=ncol){ncol=k+1;col.resize(ncol);}col[k].push_back({x,y});}
   Delta=*max_element(deg.begin(),deg.end());printf("residual degree %d (bound %d), colours %d\n",Delta,7+8*(2*K+2),ncol);if(Delta>7+8*(2*K+2))die("Delta");}
 vector<vector<pair<int,int>>> pc;for(auto&C:col)for(size_t i=0;i<C.size();i+=q/4)pc.push_back({C.begin()+i,C.begin()+min(C.size(),i+q/4)});
 int t=8*R+5;printf("finishing blocks %zu, slots after them %zu of %d\n",pc.size(),8*R+4+4*pc.size(),m);if(8*R+4+4*(int)pc.size()>=m)die("no room for finishing blocks at this size");
 for(auto&P:pc){vector<char>A(q,0),mk(q,0);int c=0;for(auto&[x,y]:P){A[x]=1;mk[x]=mk[y]=1;c++;}for(int x=0;x<q&&c<q/2;x++)if(!mk[x]){A[x]=1;c++;}if(c!=q/2)die("A");
   vector<int>I,J,I2,J2;for(int x=0;x<q;x++){(A[x]?I:J).push_back(x);if(!mk[x])(A[x]?I2:J2).push_back(x);}
   auto a=matchingOf(I),b=matchingOf(I);for(auto&[x,y]:a){put(O1,t,x,q+y);put(O2,t+2,x,q+y);}for(auto&[x,y]:b){put(O1,t+2,x,q+y);put(O2,t,x,q+y);}
   if(!crossPM(t,J)||!crossPM(t+2,J))die("complement");for(auto&[x,y]:P)inside(t+1,x,y);if(!crossPM(t+1,I2)||!crossPM(t+1,J2))die("slot 2");
   vector<int>all(q);iota(all.begin(),all.end(),0);if(!crossPM(t+3,all))die("slot 4");
   for(int x=0;x<q;x++)stA[t][x]=stA[t+1][x]=A[x];avgon+=2.0*(q/2);t+=4;}
 {vector<int>all(q);iota(all.begin(),all.end(),0);for(;t<=m;t++)if(!crossPM(t,all,false))die("regular remainder");}
 // signed matrix, then verification from the definition only
 int n=2*q;vector<vector<short>>X(n,vector<short>(2*m));for(int t=1;t<=m;t++)for(int i=0;i<n;i++){int B=i<q?1:-1,d=B*(t%2?1:-1);int a=stA[t][i%q]?-1:1,b=stA[t-1][i%q]?-1:1;X[i][t-1]=d*a*(O1[t][i]+1);X[i][m+t-1]=-d*b*(O2[t][i]+1);}
 O1.clear();O2.clear();
 long D=0;int maxdev=0;{vector<int>p(n),sg(n);for(int i=0;i<n;i++){fill(p.begin(),p.end(),-1);vector<char>s2(n,0);for(int t=0;t<2*m;t++){int o=X[i][t];if(!o)die("empty");int j=abs(o)-1;if(j==i)die("self");if(X[j][t]!=(o>0?-(i+1):i+1))die("reciprocity");if(t%2&&(o>0)==(X[i][t-1]>0))die("weekend");if(t&&j==abs(X[i][t-1])-1)die("consecutive");
     if(t<m){if(p[j]>=0)die("twice in half 1");p[j]=t;sg[j]=o>0;}else{if(s2[j])die("twice in half 2");s2[j]=1;if(p[j]<0)die("missing");if(sg[j]==(o>0))die("venue");int dv=abs(t-p[j]-m);maxdev=max(maxdev,dv);if(i<j)D+=dv;}}}}
 double bound=(q+17.)*(q+16)+2.*pc.size()*q;printf("VALID full schedule n=%d D=%ld, formula (2) %.0f, D/q^2=%.4f, written bound with actual C %.0f, lower q^2-1=%ld, max single deviation %d\n",n,D,2*avgon,(double)D/q/q,bound,(long)q*q-1,maxdev);
 if(fabs(2*avgon-D)>.5)die("formula (2)");if(D>bound)die("bound");
}
