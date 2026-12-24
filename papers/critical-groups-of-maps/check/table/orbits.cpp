// Finds, for every group order up to LIMIT, chord diagrams with connected interlace graph and that critical group.
// Usage: g++ -O2 -std=c++17 -o orbits orbits.cpp && ./orbits 180 > orbits180.log     (about 90 seconds, 2 GB)
//
// Method. The orbit of a diagram under partial duality is found by walking through its spanning quasi-trees; the number
// of quasi-trees found is compared with |K|. One representative of each orbit is extended by one chord in all ways;
// |K| grows by the factor 1 + |a M^-1|^2, where a is the new row and M = I + A. A connected graph has a vertex whose removal
// keeps it connected, and a partial dual can be taken before the chord is added. So all connected diagrams are reached.
// Limits. Diagrams are stored by a 128 bit hash (a collision can only lose diagrams), and diagrams with 126 or more
// chords are not extended. So a line MISSING alone is no proof. The groups that are missing up to 180 are excluded by
// the theorems of the paper. A group that is found is certified by its diagram: see verify.py.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> V; typedef bitset<128> B;
struct H{u64 a,b;bool operator==(const H&o)const{return a==o.a&&b==o.b;}};
struct HH{size_t operator()(const H&h)const{return h.a^(h.b*0x9E3779B97F4A7C15ULL);}};
static int minrot(const V&s){int n=s.size(),i=0,j=1,k=0;while(i<n&&j<n&&k<n){int a=s[(i+k)%n],b=s[(j+k)%n];if(a==b)k++;else{if(a>b)i+=k+1;else j+=k+1;if(i==j)j++;k=0;}}return min(i,j);}
static H canon(const V&w){ // w word of labels, length n=2m ; min over rotation and reflection
 int n=w.size(); static int pos[256]; V p(n),g(n),r(n); for(int i=0;i<256;i++)pos[i]=-1;
 for(int i=0;i<n;i++){if(pos[w[i]]<0)pos[w[i]]=i;else{p[i]=pos[w[i]];p[p[i]]=i;}}
 for(int i=0;i<n;i++)g[i]=(p[i]-i+n)%n; for(int i=0;i<n;i++)r[n-1-i]=n-g[i];
 int a=minrot(g),b=minrot(r);bool useR=false;for(int i=0;i<n;i++){int x=g[(a+i)%n],y=r[(b+i)%n];if(x!=y){useR=y<x;break;}}
 const V&c=useR?r:g;int o=useR?b:a;H h{1469598103934665603ULL^(u64)n,88172645463325252ULL+n};
 for(int i=0;i<n;i++){u64 x=c[(o+i)%n]+1;h.a=(h.a^x)*1099511628211ULL;h.a^=h.a>>29;h.b=(h.b+x*0x9E3779B97F4A7C15ULL);h.b=(h.b^(h.b>>30))*0xBF58476D1CE4E5B9ULL;h.b^=h.b>>27;}
 return h;}
static void skew(const V&w,int m,vector<V>&A){ // A_ef=+-1 if interlaced; first end = head
 int n=w.size();V f(m,-1),s(m,-1);for(int i=0;i<n;i++)(f[w[i]]<0?f[w[i]]:s[w[i]])=i;A.assign(m,V(m,0));
 for(int e=0;e<m;e++)for(int g=0;g<m;g++)if(f[e]<f[g]&&f[g]<s[e]&&s[e]<s[g]){A[e][g]=1;A[g][e]=-1;}}
static string group(vector<V> M,int n){int m=M.size();vector<int>inv;auto G=[&](int x){return __gcd(x,n);};
 for(int k=0;k<m;k++){ for(;;){int bi=-1,bj=-1,bg=n+1;for(int i=k;i<m;i++)for(int j=k;j<m;j++){int g=G(M[i][j]);if(g<bg){bg=g;bi=i;bj=j;}}
   if(bg==n)break; swap(M[k],M[bi]);for(int i=0;i<m;i++)swap(M[i][k],M[i][bj]);
   int u=1;while(__gcd(u,n)!=1||(long)u*M[k][k]%n!=bg)u++; for(int j=k;j<m;j++)M[k][j]=(long)M[k][j]*u%n;
   bool ok=true;for(int i=k+1;i<m;i++){int q=M[i][k]/bg;if(M[i][k]%bg)ok=false;if(q)for(int j=k;j<m;j++)M[i][j]=((M[i][j]-(long)q*M[k][j])%n+n)%n;}
   for(int j=k+1;j<m;j++){int q=M[k][j]/bg;if(M[k][j]%bg)ok=false;if(q)for(int i=k;i<m;i++)M[i][j]=((M[i][j]-(long)q*M[i][k])%n+n)%n;}
   if(!ok)continue; int bad=-1;for(int i=k+1;i<m&&bad<0;i++)for(int j=k+1;j<m;j++)if(M[i][j]%bg){bad=i;break;}
   if(bad<0)break; for(int j=k;j<m;j++)M[k][j]=(M[k][j]+M[bad][j])%n;}
  int g=G(M[k][k]);if(g>1)inv.push_back(g);}
 sort(inv.begin(),inv.end());string s;long pr=1;for(int x:inv){s+=(s.empty()?"":",")+to_string(x);pr*=x;}if(pr!=n){printf("ORDER ERROR %s %d\n",s.c_str(),n);exit(1);}return s;}
int main(int c,char**v){int L=atoi(v[1]);unordered_set<H,HH>seen;
 map<string,long>orb,dia;map<string,string>ex;vector<long>cnt(L+1),ocnt(L+1);
 vector<vector<V>> byK(L+1); // representatives, processed by increasing |K|
 // single chord
 auto add=[&](const V&w,int K){ H h=canon(w); if(seen.count(h))return; int m=w.size()/2;
   // BFS over feasible sets T
   unordered_set<B>vis;vector<pair<B,V>>q;q.push_back({B(),w});vis.insert(B());long nd=0;
   for(size_t z=0;z<q.size();z++){V x=q[z].second;B T=q[z].first;if(seen.insert(canon(x)).second)nd++;
     vector<V>A;skew(x,m,A);int n=2*m;V p(n),ps(m,-1);for(int i=0;i<n;i++){if(ps[x[i]]<0)ps[x[i]]=i;else{p[i]=ps[x[i]];p[p[i]]=i;}}
     for(int e=0;e<m;e++)for(int f=e+1;f<m;f++)if(A[e][f]){B U=T;U.flip(e);U.flip(f);if(!vis.insert(U).second)continue;
       V y;int d=0;do{y.push_back(x[d]);d=(d+1)%n;if(x[d]==e||x[d]==f)d=p[d];}while(d!=0);
       if((int)y.size()!=n){puts("TWIST ERROR");exit(1);} q.push_back({U,y});}}
   if((int)q.size()!=K){printf("COUNT ERROR %zu %d\n",q.size(),K);exit(1);}
   vector<V>A;skew(w,m,A);for(int i=0;i<m;i++){for(int j=0;j<m;j++)A[i][j]=(A[i][j]+K)%K;A[i][i]=1%K;}
   string s=K==1?"1":group(A,K);orb[s]++;dia[s]+=nd;ocnt[K]++;cnt[K]+=nd;if(!ex.count(s)){string t;for(int a:w)t+=(t.empty()?"":".")+to_string(a);ex[s]=t;}
   byK[K].push_back(w);};
 add(V{0,0},1);
 for(int K=1;K<=L;K++){for(size_t z=0;z<byK[K].size();z++){V w=byK[K][z];int m=w.size()/2,n=2*m;if(m>=126)continue;
   vector<V>A;skew(w,m,A);vector<vector<double>>I(m,vector<double>(2*m,0));for(int i=0;i<m;i++){for(int j=0;j<m;j++)I[i][j]=A[i][j]+(i==j);I[i][m+i]=1;}
   for(int k=0;k<m;k++){int b=k;for(int i=k;i<m;i++)if(fabs(I[i][k])>fabs(I[b][k]))b=i;swap(I[k],I[b]);double t=I[k][k];for(auto&x:I[k])x/=t;for(int i=0;i<m;i++)if(i!=k&&I[i][k]!=0){double t=I[i][k];for(int j=k;j<2*m;j++)I[i][j]-=t*I[k][j];}}
   // prefix rows u_p = z_p M^-1, z_p[e] = +1 after first end, 0 after second (sum of signed ends before gap p)
   vector<vector<double>>U(n+1,vector<double>(m,0));vector<char>op(m,0);for(int p=0;p<n;p++){int e=w[p];double s=op[e]?-1:1;op[e]=1;for(int j=0;j<m;j++)U[p+1][j]=U[p][j]+s*I[e][m+j];}
   for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){double t=0;for(int j=0;j<m;j++){double d=U[q][j]-U[p][j];t+=d*d;}
     double Kn=K*(1+t);if(t<1e-9||Kn>L+0.5)continue;int k2=(int)(Kn+0.5);if(fabs(Kn-k2)>1e-6){puts("INTEGRALITY");exit(1);}
     V x(w.begin(),w.begin()+p);x.push_back(m);x.insert(x.end(),w.begin()+p,w.begin()+q);x.push_back(m);x.insert(x.end(),w.begin()+q,w.end());add(x,k2);}
  }}
 long T=0,O=0;for(int K=1;K<=L;K++){T+=cnt[K];O+=ocnt[K];}printf("LIMIT %d diagrams %ld orbits %ld\n",L,T,O);
 for(auto&g:orb)if(g.first.find(',')!=string::npos)printf("FOUND %s : %s\n",g.first.c_str(),ex[g.first].c_str());
 for(int K=2;K<=L;K++){function<void(int,int,string)>rec=[&](int rest,int last,string s){ // factors listed increasing, each divides next
   if(rest==1){if(!orb.count(s))printf("MISSING %d (%s)\n",K,s.c_str());return;}
   for(int d=2;d<=rest;d++)if(rest%d==0&&d%last==0){int r=rest/d;if(r!=1&&r%d)continue;rec(r,d,s.empty()?to_string(d):s+","+to_string(d));}};rec(K,1,"");}
}
