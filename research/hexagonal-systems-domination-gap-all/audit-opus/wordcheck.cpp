// Referee (audit-opus) independent generator + exact solver for catacondensed systems.
// Structures: trees of hexagons with ports 0..5; a hexagon's occupied ports pairwise non-adjacent
// (no ortho fusion => no internal vertex). Abstract structures include helicene-type ones that
// collide in the plane; 'lattice' flag marks those realizable in the hexagonal lattice with the
// dual graph equal to the tree (standard catacondensed hexagonal systems).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u64;
static inline int pc(u64 x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
static inline int tz(u64 x){unsigned long long lo=(unsigned long long)x; return lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(x>>64));}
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
    G g; g.V=lab.size(); if(g.V!=4*n+2){fprintf(stderr,"bad V %d n %d\n",g.V,n); exit(1);} if(g.V>128){fprintf(stderr,"too big\n");exit(1);}
    g.N.assign(g.V,0); for(int i=0;i<g.V;i++) g.N[i]|=((u64)1)<<i;
    set<pair<int,int>> E;
    for(int u=0;u<n;u++)for(int k=0;k<6;k++){int a=lab[f(6*u+k)],b=lab[f(6*u+(k+1)%6)]; g.N[a]|=((u64)1)<<b; g.N[b]|=((u64)1)<<a; E.insert({min(a,b),max(a,b)});}
    if((int)E.size()!=5*n+1){fprintf(stderr,"bad E\n");exit(1);}
    return g;
}
static int best; static u64 bestset;
static void dom(const G& g,u64 domd,u64 chosen,int cnt,bool indep){
    u64 all=(g.V==128)?~(u64)0:((((u64)1)<<g.V)-1);
    u64 und=all&~domd;
    if(!und){ if(cnt<best){best=cnt;bestset=chosen;} return; }
    if(cnt+(pc(und)+3)/4>=best) return;
    // choose undominated vertex with fewest candidates
    int bu=-1,bc=99; u64 bcand=0;
    for(u64 m=und;m;m&=m-1){int u=tz(m); u64 cand=g.N[u]; if(indep) cand&=und; int c=pc(cand);
        if(c<bc){bc=c;bu=u;bcand=cand; if(c<=1) break;}}
    if(bc==0) return;
    for(u64 m=bcand;m;m&=m-1){int w=tz(m); dom(g,domd|g.N[w],chosen|(((u64)1)<<w),cnt+1,indep);}
}
static int solve(const G& g,bool indep,u64* w){best=g.V+1; bestset=0; dom(g,0,0,0,indep); if(w)*w=bestset; return best;}
static void verifyset(const G& g,u64 X,bool indep,int k){
    if(pc(X)!=k){fprintf(stderr,"size\n");exit(1);}
    u64 d=0; for(int i=0;i<g.V;i++) if(X>>i&1){ d|=g.N[i]; if(indep && (g.N[i]&X&~(((u64)1)<<i))){fprintf(stderr,"not indep\n");exit(1);} }
    u64 all=(g.V==128)?~(u64)0:((((u64)1)<<g.V)-1); if(d!=all){fprintf(stderr,"not dom\n");exit(1);}
}

static int pos_;
static string W_;
static void parse(S& s,int u,int inport){ // u entered via inport (port 0 for root uses offset)
    char c=W_[pos_++];
    auto child=[&](int port){ int v=s.n++; s.nb.push_back({-1,-1,-1,-1,-1,-1}); s.np.push_back({-1,-1,-1,-1,-1,-1});
        s.nb[u][port]=v; s.np[u][port]=0; s.nb[v][0]=u; s.np[v][0]=port; parse(s,v,0);};
    if(c=='E') return; if(c=='A') child(2); else if(c=='S') child(3); else if(c=='R') child(4);
    else if(c=='F'){ child(2); child(4);} else {fprintf(stderr,"bad letter\n"); exit(1);}
}
int main(){
    string w;
    while(cin>>w){ W_=w; pos_=0; S s; s.n=1; s.nb.push_back({-1,-1,-1,-1,-1,-1}); s.np.push_back({-1,-1,-1,-1,-1,-1});
        parse(s,0,0); if(pos_!=(int)w.size()){fprintf(stderr,"trailing\n");exit(1);}
        int n=s.n; bool L=lattice(s); G g=build(s); u64 X,Y; int ga=solve(g,false,&X), ii=solve(g,true,&Y);
        verifyset(g,X,false,ga); verifyset(g,Y,true,ii);
        int b=0; for(int u=0;u<n;u++){int c=0; for(int q=0;q<6;q++) c+=s.nb[u][q]>=0; b+=c==3;}
        int gap=ii-ga;
        printf("%s n=%d lattice=%d b=%d gamma=%d i=%d gap=%d floor=%d ineq8=%d<=%d %s\n",w.c_str(),n,(int)L,b,ga,ii,gap,(n-1)/7,8*gap+3*b,2*(n-1),(8*gap+3*b<=2*(n-1))?"ok":"VIOLATION");
        fflush(stdout);
    }
}
