// Independent audit code (Opus referee). Hash-based NNI BFS on leaf-coloured
// rooted binary trees (leaf 0 implicit above the root). Exact 64-bit canonical keys.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64;
static int M;        // leaves other than 0
static int B;        // number of colours (base)
struct T { int8_t l[32], r[32], col[32]; int root; };
// nodes: leaves 0..M-1 ; internal M..2M-2
static u128 canon(const T&t,int v,int&len){
  if(v<M){ len=1; return (u128)(t.col[v]+1)<<124; }
  int la,lb; u128 a=canon(t,t.l[v],la), b=canon(t,t.r[v],lb);
  if(b<a){swap(a,b);swap(la,lb);}
  len=1+la+lb; return ((u128)15<<124) | (a>>4) | (b>>(4+4*la));
}
static u64 key(const T&t){
  int len; u128 c=canon(t,t.root,len); // len = 2M-1
  u64 shape=0, colv=0; int nb=0;
  for(int i=0;i<len;i++){ int tok=(int)(c>>(124-4*i))&15;
    if(i>0 && i<len-1){ shape=(shape<<1)|(tok==15); nb++; }
    if(tok!=15) colv=colv*B+(tok-1); }
  return ((colv<<nb)|shape)+1;
}
static T decode(u64 k){
  k-=1; int nb=2*M-3; u64 shape=k&((1ULL<<nb)-1); u64 colv=k>>nb;
  vector<int> tok(2*M-1); tok[0]=15; vector<int> cols;
  for(int i=0;i<M;i++){cols.push_back(colv%B); colv/=B;} reverse(cols.begin(),cols.end());
  int ci=0;
  for(int i=1;i<2*M-2;i++) tok[i]=((shape>>(nb-i))&1)?15:0;
  tok[2*M-2]=0;
  T t; int nl=0, ni=M; int pos=0;
  function<int()> build=[&]()->int{ int x=tok[pos++]; if(x!=15){ int v=nl++; t.col[v]=cols[ci++]; return v;}
     int v=ni++; int a=build(); int b=build(); t.l[v]=a; t.r[v]=b; return v; };
  if(M==1){t.col[0]=cols[0]; t.root=0; return t;}
  t.root=build(); return t;
}
static void neigh(const T&t0, vector<u64>&out){
  T t=t0;
  for(int p=M;p<2*M-1;p++) for(int s=0;s<2;s++){
    int c = s? t.r[p]: t.l[p]; if(c<M) continue;
    int C = s? t.l[p]: t.r[p]; int A=t.l[c], Bn=t.r[c];
    // variant 1: c=(A,C), p=(c,Bn)
    t.l[c]=A; t.r[c]=C; if(s){t.r[p]=c; t.l[p]=Bn;} else {t.l[p]=c; t.r[p]=Bn;}
    out.push_back(key(t));
    t.l[c]=Bn; t.r[c]=C; if(s){t.l[p]=A;} else {t.r[p]=A;}
    out.push_back(key(t));
    t=t0;
  }
}
// open addressing set
struct HSet{ vector<u64> a; u64 mask; size_t n=0;
  HSet(int bits){a.assign(1ULL<<bits,0);mask=(1ULL<<bits)-1;}
  static u64 h(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
  bool insert(u64 k){u64 i=h(k)&mask; while(a[i]){ if(a[i]==k) return false; i=(i+1)&mask;} a[i]=k; n++; if(n*10>a.size()*9){fprintf(stderr,"table full\n");exit(3);} return true;}
  bool has(u64 k)const{u64 i=h(k)&mask; while(a[i]){ if(a[i]==k) return true; i=(i+1)&mask;} return false;}
};
// parse term with labels -> T, given colour map
static T parse(const string&s, const vector<int>&cmap){
  T t; int nl=0, ni=M; size_t pos=0;
  function<int()> rec=[&]()->int{ if(s[pos]=='('){ pos++; int a=rec(); pos++; /*,*/ int b=rec(); pos++; int v=ni++; t.l[v]=a;t.r[v]=b; return v;}
     int x=0; while(isdigit(s[pos])) x=x*10+(s[pos++]-'0'); int v=nl++; t.col[v]=cmap[x]; return v; };
  t.root=rec(); return t;
}
// BFS: layers; optional stop set checking
static u64 TARGET=0; static bool KEEP=true;
static vector<vector<u64>> bfs(u64 src,int radius,HSet&vis,const HSet*other,int&hitlayer){
  vector<vector<u64>> L; L.push_back({src}); vis.insert(src); hitlayer=-1;
  if(other&&other->has(src)) {hitlayer=0;}
  for(int d=0; d<radius; d++){
    vector<u64> nxt; const auto&cur=L[d]; size_t CH=1<<16;
    for(size_t st=0; st<cur.size(); st+=CH*8){
      size_t en=min(cur.size(),st+CH*8);
      vector<vector<u64>> buf(8);
      #pragma omp parallel for schedule(dynamic,1024)
      for(size_t i=st;i<en;i++){ T t=decode(cur[i]); auto&b=buf[omp_get_thread_num()]; neigh(t,b);}      
      for(auto&b:buf) for(u64 k:b) if(vis.insert(k)) nxt.push_back(k);
    }
    L.push_back(move(nxt)); if(!KEEP){ vector<u64>().swap(L[d]); }
    if(TARGET) for(u64 k:L.back()) if(k==TARGET) printf("target found at distance %d\n",d+1);
    if(other && hitlayer<0) for(u64 k:L.back()) if(other->has(k)){hitlayer=d+1;break;}
    fprintf(stderr,"  layer %d: %zu (vis %zu)\n",d+1,L.back().size(),vis.n);
    if(L.back().empty()) break;
  }
  return L;
}
int main(int argc,char**argv){
  string mode=argv[1];
  if(mode=="pair"){ // pair <colourspec> S T rS rT tablebits
    // colourspec: 12 ints colour of labels 1..12
    string cs=argv[2]; vector<int> cmap(13,0); {stringstream ss(cs); for(int i=1;i<=12;i++){int x; char c; ss>>x; cmap[i]=x; if(i<12) ss>>c;} }
    M=12; B=*max_element(cmap.begin(),cmap.end())+1;
    T s=parse(argv[3],cmap), t=parse(argv[4],cmap); int rS=atoi(argv[5]), rT=atoi(argv[6]); int bits=atoi(argv[7]);
    // sanity: decode(key) round trip
    u64 ks=key(s), kt=key(t); if(key(decode(ks))!=ks||key(decode(kt))!=kt){puts("roundtrip fail");return 1;}
    int hl; KEEP=false; TARGET=kt;
    HSet* hs=new HSet(bits); auto LS=bfs(ks,rS,*hs,nullptr,hl);
    // dist of T from S if within rS
    for(size_t d=0;d<LS.size();d++) for(u64 k:LS[d]) if(k==kt) printf("T found at distance %zu from S\n",d);
    LS.clear(); LS.shrink_to_fit();
    TARGET=0;
    HSet* ht=new HSet(atoi(argv[8])); auto LT=bfs(kt,rT,*ht,hs,hl);
    printf("S-ball radius %d size %zu; T-ball radius %d size %zu; first T-layer meeting S-ball: %d\n",rS,hs->n,rT,ht->n,hl);
    if(hl<0) printf("LOWER BOUND: d(S,T) >= %d in this colouring\n", rS+rT+1);
    else printf("d(S,T) <= %d\n", rS+hl);
    return 0;
  }
  if(mode=="ecc"){ // ecc n : diameter over all shapes, labelled, full BFS
    int n=atoi(argv[2]); M=n-1; B=M; // labels 1..M -> colours 0..M-1
    // enumerate rooted shapes via all-same colour BFS
    int saveB=B; B=1; vector<int> c1(M+1,0);
    // caterpillar term
    string cat="1"; for(int i=2;i<=M;i++) cat="("+cat+","+to_string(i)+")";
    T t=parse(cat,c1); HSet sh(20); int hl; auto L=bfs(key(t),100,sh,nullptr,hl);
    vector<u64> shapes; for(auto&l:L) for(u64 k:l) shapes.push_back(k);
    fprintf(stderr,"rooted shapes %zu\n",shapes.size());
    // unrooted canonical: reroot at every leaf. Build unrooted adjacency incl leaf 0.
    map<u64,u64> rep; // min reroot key -> rooted shape key
    for(u64 k:shapes){ T s=decode(k); int N=2*M; // node 2M-1 = leaf0
      vector<vector<int>> adj(N); auto add=[&](int a,int b){adj[a].push_back(b);adj[b].push_back(a);};
      for(int v=M;v<2*M-1;v++){add(v,s.l[v]);add(v,s.r[v]);} add(2*M-1,s.root);
      u64 best=~0ULL; vector<int> leaves; for(int i=0;i<M;i++)leaves.push_back(i); leaves.push_back(2*M-1);
      for(int z:leaves){ // root at neighbour of z, z becomes leaf 0
        T r; int nl=0,ni=M; function<int(int,int)> rec=[&](int v,int par)->int{ if(adj[v].size()==1){int x=nl++; r.col[x]=0; return x;}
          int ch[2],c=0; for(int w:adj[v]) if(w!=par) ch[c++]=rec(w,v); int x=ni++; r.l[x]=ch[0]; r.r[x]=ch[1]; return x;};
        r.root=rec(adj[z][0],z); best=min(best,key(r)); }
      if(!rep.count(best)) rep[best]=k; }
    fprintf(stderr,"unrooted shapes %zu\n",rep.size());
    B=saveB; int diam=0, rad=1000;
    for(auto&[u,k]:rep){ T s=decode((B=1,k)); B=saveB; for(int i=0;i<M;i++) s.col[i]=i; // label leaves distinctly
      HSet vis(n<=10?23:27); auto LL=bfs(key(s),1000,vis,nullptr,hl);
      int e=(int)LL.size()-1; if(LL.back().empty()) e--; diam=max(diam,e); rad=min(rad,e);
      printf("n=%d shape %llx ecc %d states %zu\n",n,(unsigned long long)k,e,vis.n); fflush(stdout);}
    printf("n=%d DIAMETER %d RADIUS %d\n",n,diam,rad); return 0;
  }
}
