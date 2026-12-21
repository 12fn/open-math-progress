// For each tree (parent array on stdin), enumerate all labelings, distinct columns,
// and test every degree-3 fiber (distinct-column ring) for connectivity under quadratic moves.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  bool rootrow = argc>1 && string(argv[1])=="root";
  int n; string shape;
  while(cin>>n>>shape){
    vector<int> par(n,-1); for(int i=1;i<n;i++) cin>>par[i];
    int R = rootrow?5:4;
    set<vector<int>> S;
    for(uint32_t w=0; w < (1u<<n); w++){
      vector<int> a(R,0);
      if(rootrow) a[0]=w&1;
      int off = rootrow?1:0;
      for(int c=1;c<n;c++){ int p=par[c]; a[off+2*((w>>p)&1)+((w>>c)&1)]++; }
      S.insert(a);
    }
    vector<vector<int>> C(S.begin(),S.end()); int m=C.size();
    vector<uint64_t> code(m);
    for(int i=0;i<m;i++){ uint64_t k=0; for(int r=0;r<R;r++) k=k*64+C[i][r]; code[i]=k; }
    // sum of codes works since each coordinate of a 3-sum < 64
    struct T{uint64_t k; uint16_t i,j,l;};
    vector<T> v; v.reserve((size_t)m*(m+1)*(m+2)/6);
    for(int i=0;i<m;i++)for(int j=i;j<m;j++)for(int l=j;l<m;l++) v.push_back({code[i]+code[j]+code[l],(uint16_t)i,(uint16_t)j,(uint16_t)l});
    sort(v.begin(),v.end(),[](const T&a,const T&b){return a.k<b.k;});
    long bad=0, fibers=0; vector<string> ex;
    unordered_map<int,int> uf;
    function<int(int)> f=[&](int x){ while(uf[x]!=x){uf[x]=uf[uf[x]]; x=uf[x];} return x;};
    for(size_t s=0;s<v.size();){
      size_t e=s; while(e<v.size()&&v[e].k==v[s].k) e++;
      fibers++;
      if(e-s>1){
        uf.clear();
        for(size_t t=s;t<e;t++){ for(int x:{v[t].i,v[t].j,v[t].l}) if(!uf.count(x)) uf[x]=x; }
        for(size_t t=s;t<e;t++){ int a=f(v[t].i); uf[a]=f(v[t].j); a=f(v[t].j); uf[a]=f(v[t].l);}        
        int r0=f(v[s].i); bool ok=true;
        for(size_t t=s+1;t<e;t++) if(f(v[t].i)!=r0) ok=false;
        if(!ok){ bad++; if(ex.size()<3){ string q; for(size_t t=s;t<e;t++){ q+="{"; for(int x:{v[t].i,v[t].j,v[t].l}){ q+="("; for(int r=0;r<R;r++) q+=to_string(C[x][r])+(r<R-1?",":""); q+=")";} q+="} ";} ex.push_back(q);} }
      }
      s=e;
    }
    printf("%d %s cols=%d deg3fibers=%ld disconnected=%ld\n",n,shape.c_str(),m,fibers,bad);
    for(auto&q:ex) printf("   ex: %s\n",q.c_str());
    fflush(stdout);
  }
}
