// Referee (audit-opus) independent generator + exact solver for catacondensed systems.
// Structures: trees of hexagons with ports 0..5; a hexagon's occupied ports pairwise non-adjacent
// (no ortho fusion => no internal vertex). Abstract structures include helicene-type ones that
// collide in the plane; 'lattice' flag marks those realizable in the hexagonal lattice with the
// dual graph equal to the tree (standard catacondensed hexagonal systems).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
struct S { int n; vector<array<int,6>> nb; vector<array<int,6>> np; }; // neighbor node / its port
static string canon_from(const S& s,int st,int p,int o){
    string out; out.reserve(s.n*2);
    // iterative DFS: (node, entry port)
    function<void(int,int,int)> rec=[&](int u,int ep,int par){
        int bits=0;
        for(int k=0;k<6;k++){int q=((ep+o*k)%6+6)%6; if(s.nb[u][q]>=0) bits|=1<<k;}
        out.push_back('A'+bits);
        for(int k=0;k<6;k++){int q=((ep+o*k)%6+6)%6; int v=s.nb[u][q]; if(v>=0&&!(k==0&&par>=0)) rec(v,s.np[u][q],u);}
    };
    // root: start port p (need not be occupied)
    rec(st,p,-1);
    return out;
}
static string canon(const S& s){
    string best;
    for(int u=0;u<s.n;u++)for(int p=0;p<6;p++)for(int o=-1;o<=1;o+=2){
        // to keep root unambiguous and not treat port p as parent, par=-1
        string c=canon_from(s,u,p,o); if(best.empty()||c<best) best=c;}
    return best;
}
// lattice realization: axial dirs, port k of a hexagon -> neighbor in direction k
static const int DQ[6]={1,1,0,-1,-1,0}, DR[6]={0,-1,-1,0,1,1};
static bool lattice(const S& s){
    // place node 0 at origin with port k -> direction k; child entered at port pv from parent dir d:
    // child's port pv points back (direction d+3); orientation consistent => child's port j -> dir (d+3 + j - pv)
    vector<int> rot(s.n,-1); vector<pair<int,int>> pos(s.n);
    rot[0]=0; pos[0]={0,0}; vector<int> st={0};
    while(!st.empty()){int u=st.back(); st.pop_back();
        for(int k=0;k<6;k++){int v=s.nb[u][k]; if(v<0||rot[v]>=0) continue;
            int d=(rot[u]+k)%6; pos[v]={pos[u].first+DQ[d],pos[u].second+DR[d]};
            rot[v]=((d+3-s.np[u][k])%6+6)%6; st.push_back(v);} }
    set<pair<int,int>> cells(pos.begin(),pos.end()); if((int)cells.size()!=s.n) return false;
    // lattice adjacency must equal tree adjacency
    map<pair<int,int>,int> id; for(int i=0;i<s.n;i++) id[pos[i]]=i;
    int adj=0; for(int i=0;i<s.n;i++) for(int d=0;d<6;d++){auto it=id.find({pos[i].first+DQ[d],pos[i].second+DR[d]}); if(it!=id.end()) adj++;}
    return adj==2*(s.n-1);
}
struct G { int V; vector<u64> N; }; // closed neighbourhoods
static G build(const S& s){
    int n=s.n; vector<int> par(6*n); iota(par.begin(),par.end(),0);
    function<int(int)> f=[&](int x){return par[x]==x?x:par[x]=f(par[x]);};
    for(int u=0;u<n;u++)for(int k=0;k<6;k++){int v=s.nb[u][k]; if(v<0||v<u) continue; int pv=s.np[u][k];
        // u edge (k,k+1) glued to v edge (pv,pv+1) reversed
        int a=6*u+k,b=6*u+(k+1)%6,c=6*v+pv,d=6*v+(pv+1)%6; par[f(a)]=f(d); par[f(b)]=f(c);}
    map<int,int> lab; for(int x=0;x<6*n;x++){int r=f(x); if(!lab.count(r)){int t=lab.size(); lab[r]=t;}}
    G g; g.V=lab.size(); if(g.V!=4*n+2){fprintf(stderr,"bad V %d n %d\n",g.V,n); exit(1);} if(g.V>64){fprintf(stderr,"too big\n");exit(1);}
    g.N.assign(g.V,0); for(int i=0;i<g.V;i++) g.N[i]|=1ULL<<i;
    set<pair<int,int>> E;
    for(int u=0;u<n;u++)for(int k=0;k<6;k++){int a=lab[f(6*u+k)],b=lab[f(6*u+(k+1)%6)]; g.N[a]|=1ULL<<b; g.N[b]|=1ULL<<a; E.insert({min(a,b),max(a,b)});}
    if((int)E.size()!=5*n+1){fprintf(stderr,"bad E\n");exit(1);}
    return g;
}
static int best; static u64 bestset;
static void dom(const G& g,u64 domd,u64 chosen,int cnt,bool indep){
    u64 all=(g.V==64)?~0ULL:((1ULL<<g.V)-1);
    u64 und=all&~domd;
    if(!und){ if(cnt<best){best=cnt;bestset=chosen;} return; }
    if(cnt+(__builtin_popcountll(und)+3)/4>=best) return;
    // choose undominated vertex with fewest candidates
    int bu=-1,bc=99; u64 bcand=0;
    for(u64 m=und;m;m&=m-1){int u=__builtin_ctzll(m); u64 cand=g.N[u]; if(indep) cand&=und; int c=__builtin_popcountll(cand);
        if(c<bc){bc=c;bu=u;bcand=cand; if(c<=1) break;}}
    if(bc==0) return;
    for(u64 m=bcand;m;m&=m-1){int w=__builtin_ctzll(m); dom(g,domd|g.N[w],chosen|(1ULL<<w),cnt+1,indep);}
}
static int solve(const G& g,bool indep,u64* w){best=g.V+1; bestset=0; dom(g,0,0,0,indep); if(w)*w=bestset; return best;}
static void verifyset(const G& g,u64 X,bool indep,int k){
    if(__builtin_popcountll(X)!=k){fprintf(stderr,"size\n");exit(1);}
    u64 d=0; for(int i=0;i<g.V;i++) if(X>>i&1){ d|=g.N[i]; if(indep && (g.N[i]&X&~(1ULL<<i))){fprintf(stderr,"not indep\n");exit(1);} }
    u64 all=(g.V==64)?~0ULL:((1ULL<<g.V)-1); if(d!=all){fprintf(stderr,"not dom\n");exit(1);}
}
int main(int argc,char**argv){
    int NMAX=atoi(argv[1]); const char* dumpdir=argc>2?argv[2]:nullptr;
    S one; one.n=1; one.nb.push_back({-1,-1,-1,-1,-1,-1}); one.np.push_back({-1,-1,-1,-1,-1,-1});
    map<string,S> cur; cur[canon(one)]=one;
    for(int n=1;n<=NMAX;n++){
        if(n>1){ map<string,S> nxt;
            for(auto& [k,s]:cur) for(int u=0;u<s.n;u++) for(int p=0;p<6;p++){
                if(s.nb[u][p]>=0||s.nb[u][(p+1)%6]>=0||s.nb[u][(p+5)%6]>=0) continue;
                S t=s; int v=t.n++; t.nb.push_back({-1,-1,-1,-1,-1,-1}); t.np.push_back({-1,-1,-1,-1,-1,-1});
                t.nb[u][p]=v; t.np[u][p]=0; t.nb[v][0]=u; t.np[v][0]=p;
                string c=canon(t); if(!nxt.count(c)) nxt[c]=t; }
            cur.swap(nxt); }
        // stats
        map<tuple<int,int,int,int>,long> hist; long lat=0,ab=0; int maxgapL=-99,maxgapA=-99; long viol=0,violA=0;
        FILE* dump=nullptr; if(dumpdir){char fn[256]; snprintf(fn,256,"%s/gap_n%d.txt",dumpdir,n); dump=fopen(fn,"w");}
        for(auto& [k,s]:cur){
            bool L=lattice(s); G g=build(s); u64 X,Y; int ga=solve(g,false,&X), ii=solve(g,true,&Y);
            verifyset(g,X,false,ga); verifyset(g,Y,true,ii);
            int b=0; for(int u=0;u<s.n;u++){int c=0; for(int q=0;q<6;q++) c+=s.nb[u][q]>=0; b+=c==3;}
            int gap=ii-ga; bool ok=8*gap+3*b<=2*(n-1) && 7*gap<=n-1;
            if(L){lat++; maxgapL=max(maxgapL,gap); if(!ok) viol++; hist[{n,b,ga,ii}]++;}
            else {ab++; maxgapA=max(maxgapA,gap); if(!ok) violA++;}
            if(dump && gap>0) fprintf(dump,"%s %d L=%d b=%d g=%d i=%d\n",k.c_str(),n,(int)L,b,ga,ii);
        }
        if(dump) fclose(dump);
        printf("n=%d lattice=%ld nonlattice=%ld maxgap_lattice=%d maxgap_nonlattice=%d floor=%d viol_lattice=%ld viol_nonlattice=%ld\n",
            n,lat,ab,maxgapL,ab?maxgapA:-1,(n-1)/7,viol,violA);
        for(auto& [t,c]:hist) printf("  H %d %d %d %d %ld\n",get<0>(t),get<1>(t),get<2>(t),get<3>(t),c);
        fflush(stdout);
    }
}
