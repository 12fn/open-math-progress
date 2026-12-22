// Referee's own exact-cover search. Differences from author's: MRV pair choice, no fixed first word;
// symmetry = letters never touched so far are interchangeable, so they must be introduced in increasing order.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 M;
int n,q; long long nodes; vector<vector<int>> wit; bool fixed0=false;
struct W{M c; vector<int> w; int letters;};
vector<W> all;
inline int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
M diag=0,inc[16];
M bit(int a,int b){return (M)1<<(a*q+b);}
bool go(M left,int slots,int seen,const vector<int>&cand){
  ++nodes; if(!slots) return left==0; if(!left) return false;
  if(pc(left)>slots*n*(n-1)/2||pc(left&diag)>slots*(n/2)) return false;
  int need=0; for(int x=0;x<q;x++){int d=pc(left&inc[x]); if(left&bit(x,x)){need+=2;d=max(0,d-2*(n-2));} need+=(d+n-2)/(n-1);}
  if(need>slots*n) return false;
  vector<int> c; vector<int> cnt(q*q,0);
  for(int i:cand) if((all[i].c&~left)==0){c.push_back(i);}
  for(int i:c){M m=all[i].c; for(int j=0;j<q*q;j++) if(m>>j&1) cnt[j]++;}
  int best=-1; for(int j=0;j<q*q;j++) if(left>>j&1){ if(!cnt[j]) return false; if(best<0||cnt[j]<cnt[best]) best=j;}
  int s2=seen|1<<(best/q)|1<<(best%q);
  // unseen letters: those outside s2 must appear in the word as the smallest unseen ones, in order of first appearance.
  // Masks can have several words; canonical test done on the mask's stored representative's SET of letters:
  for(int i:c) if(all[i].c>>best&1){
    int fresh=all[i].letters&~s2; int k=__builtin_popcount(fresh); int un=((1<<q)-1)&~s2; int f=0;
    for(int t=0,x=0;t<k;x++) if(un>>x&1){f|=1<<x;t++;}
    if(f!=fresh) continue; // only the smallest unseen letters (set-level symmetry breaking, sound for masks)
    if(go(left&~all[i].c,slots-1,s2|all[i].letters,c)){wit.push_back(all[i].w);return true;}
  }
  return false;
}
int main(int ac,char**av){ n=atoi(av[1]);q=atoi(av[2]);int m=atoi(av[3]);
  M sq=0; for(int a=0;a<q;a++){inc[a]=0;} for(int a=0;a<q;a++)for(int b=0;b<q;b++){sq|=bit(a,b); if(a==b)diag|=bit(a,b); else{inc[a]|=bit(a,b);inc[b]|=bit(a,b);}}
  map<pair<uint64_t,uint64_t>,W> u; long T=1;for(int i=0;i<n;i++)T*=q;
  for(long t=0;t<T;t++){vector<int>w(n);long v=t;for(int i=n-1;i>=0;i--){w[i]=v%q;v/=q;} M c=0;int l=0;for(int i=0;i<n;i++){l|=1<<w[i];for(int j=i+1;j<n;j++)c|=bit(w[i],w[j]);}
    u.insert({{(uint64_t)(c>>64),(uint64_t)c},{c,w,l}});}
  for(auto&p:u)all.push_back(p.second);
  vector<int>c(all.size());iota(c.begin(),c.end(),0);
  bool r;
  if(ac>4){ // forced first word
    vector<int>w;for(int i=4;i<4+n;i++)w.push_back(atoi(av[i])); M k=0;int l=0;for(int i=0;i<n;i++){l|=1<<w[i];for(int j=i+1;j<n;j++)k|=bit(w[i],w[j]);}
    r=go(sq&~k,m-1,l,c); if(r)wit.push_back(w);
  } else r=go(sq,m,0,c);
  printf("n=%d q=%d m=%d %s nodes %lld masks %zu\n",n,q,m,r?"FOUND":"NONE",nodes,all.size());
  if(r){ // recheck
    vector<int>s(q*q,0);for(auto&w:wit){set<int>d;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)d.insert(w[i]*q+w[j]);for(int x:d)s[x]++;}
    for(int x:s)if(x!=1){puts("BAD");return 1;} puts("  witness rechecked");}
}
