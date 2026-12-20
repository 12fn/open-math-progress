// Brute-force (no pruning) cross-check of ref_search on tiny cases: enumerate ALL 6^C(n,3) identity-
// normalised rule systems on [n] and compute min over K-sets of #perms of the K-set obeying the rules.
// Usage: brute K n   (needs 6^C(n,3) small: (4,5),(5,5),(3,4),(4,4))
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  int K=atoi(argv[1]), n=atoi(argv[2]);
  vector<array<int,3>> T; for(int c=2;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)T.push_back({a,b,c});
  int m=T.size();
  // perms of [n] directly; a K-set's restricted words obeying rules = distinct restrictions? No: count
  // perms of the K-set itself. Build per K-set list of perms of that set and per triple the bitmask.
  vector<vector<int>> Ks; for(int msk=0;msk<(1<<n);msk++) if(__builtin_popcount(msk)==K){vector<int>v;for(int i=0;i<n;i++)if(msk>>i&1)v.push_back(i);Ks.push_back(v);}
  const int NC[6][2]={{0,1},{0,2},{1,0},{1,2},{2,0},{2,1}};
  int KF=1; for(int i=2;i<=K;i++)KF*=i;
  // allow[kset][triple][d] as bitmask over KF (<=120 -> use two u64)
  struct M{unsigned long long a,b;};
  vector<vector<array<M,6>>> allow(Ks.size(), vector<array<M,6>>(m));
  vector<vector<int>> inK(Ks.size());
  for(size_t k=0;k<Ks.size();k++){
    vector<int> p=Ks[k]; vector<vector<int>> P; do P.push_back(p); while(next_permutation(p.begin(),p.end()));
    for(int t=0;t<m;t++){ bool in=true; for(int x:T[t]) if(find(Ks[k].begin(),Ks[k].end(),x)==Ks[k].end()) in=false; if(!in)continue; inK[k].push_back(t);
      for(int d=0;d<6;d++){ M mm{0,0}; int x=T[t][NC[d][0]], pos=NC[d][1];
        for(int q=0;q<KF;q++){ int seen=0,r=-1; for(int y:P[q]) if(y==T[t][0]||y==T[t][1]||y==T[t][2]){ if(y==x) r=seen; seen++;} if(r!=pos){ if(q<64) mm.a|=1ULL<<q; else mm.b|=1ULL<<(q-64);} }
        allow[k][t][d]=mm; } } }
  vector<int> f(m,0); map<int,long long> hist; long long total=1; for(int i=0;i<m;i++) total*=6;
  for(long long it=0;it<total;it++){
    long long x=it; for(int i=0;i<m;i++){f[i]=x%6;x/=6;}
    int mn=1000;
    for(size_t k=0;k<Ks.size();k++){ M a{~0ULL,~0ULL}; for(int t:inK[k]){a.a&=allow[k][t][f[t]].a;a.b&=allow[k][t][f[t]].b;}
      int c=__builtin_popcountll(a.a&(KF>=64?~0ULL:((1ULL<<KF)-1)))+(KF>64?__builtin_popcountll(a.b&((1ULL<<(KF-64))-1)):0); mn=min(mn,c);}
    hist[mn]++;
  }
  long long cum=0; printf("brute K=%d n=%d:",K,n); for(auto it=hist.rbegin();it!=hist.rend();++it){cum+=it->second; printf(" s>=%d:%lld",it->first,cum);} printf("\n");
}
