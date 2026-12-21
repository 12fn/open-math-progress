// Exploratory generator and heuristic only. The verifiers use neither this
// shape decomposition nor these move scores.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;
constexpr int M=26, V=2*M;
int n;
mt19937 gen;
vector<string> shapes(){
    vector<string> r[M+1];
    r[1]={"x"};
    for(int i=2;i<=n/2;i++)
      for(int a=1;a<=i/2;a++)
        for(auto &s:r[a])for(auto &t:r[i-a])if(s<=t || 2*a<i)
            r[i].push_back("("+s+t+")");
    vector<string> h;
    if(n%2==0)
      for(auto &s:r[n/2])for(auto &t:r[n/2])if(s<=t)
        h.push_back("("+s.substr(1,s.size()-2)+t+")");
    for(int a=1;a<=n/3;a++)for(int b=a;b<=(n-a)/2;b++){
        int c=n-a-b;
        if(2*c>=n)continue;
        for(auto &s:r[a])for(auto &t:r[b])if(a<b||s<=t)
            for(auto &u:r[c])if(b<c||t<=u)h.push_back("("+s+t+u+")");
    }
    return h;
}
struct Tree{
    int adj[V][3]{},deg[V]{};
    void add(int a,int b){
        adj[a][deg[a]++]=b;
        adj[b][deg[b]++]=a;
    }
    void cut(int a,int b){
        int j=0;
        while(adj[a][j]!=b)j++;
        adj[a][j]=adj[a][--deg[a]];
    }
    int drop(int x){
        int v=adj[x][0]; cut(v,x); deg[x]=0;
        int a=adj[v][0],b=adj[v][1];
        cut(a,v);cut(b,v); deg[v]=0;
        add(a,b);
        return v;
    }
    void insert(int v,int x,int a,int b){
        cut(a,b);cut(b,a);
        add(v,a);add(v,b);add(v,x);
    }
    int parse(const char*& p,int &u,int &x){
        char c=*p++;
        if(c!='(')return c=='x'?x++:c-'a';
        int v=u++;
        while(*p!=')')add(v,parse(p,u,x));
        ++p;
        return v;
    }
    void read(const string&s){int u=n,x=0;auto p=s.c_str();parse(p,u,x);}
    string encode(int v,int p=-1){
        if(v<n)return string(1,char('a'+v));
        string s="(";
        for(int j=0;j<3;j++)if(adj[v][j]!=p)s+=encode(adj[v][j],v);
        return s+")";
    }
    void randomize(){
        add(0,1);
        for(int i=2;i<n;i++){
            // Uniform edge via the child vertex when rooted at 0
            int u=gen()%(2*i-3)+1;
            if(u>=i)u+=n-i;
            int p[V];p[0]=-1;
            auto dfs=[&](auto&& f,int a)->void{
                for(int j=0;j<deg[a];j++){
                    int b=adj[a][j]; if(b==p[a])continue;
                    p[b]=a; f(f,b);
                }
            };
            dfs(dfs,0);
            insert(n+i-2,i,u,p[u]);
        }
    }
};
struct Branch {int a,b; unsigned mask;};
struct Rooted{
    Branch z[V];
    int k;
    int dfs(Tree &t,int v,int p){
        if(v<n)return v;
        int a=-1,b=-1;
        for(int j=0;j<3;j++)if(t.adj[v][j]!=p){
            int u=dfs(t,t.adj[v][j],v);
            if(a<0)a=u;else b=u;
        }
        z[k]={a,b,z[a].mask|z[b].mask};
        return k++;
    }
    void init(Tree &t,int x){
        k=n;
        for(int i=0;i<n;i++)z[i]={0,0,1u<<i};
        dfs(t,t.adj[x][0],x);
    }
} host[M];
struct Count{int s,p,t,q,f;}; // common rooted subsets, sizes 1..5
struct Row{Count c[V],d[V];}; // d requires both children of opponent
struct Score{int six,five;};
struct Moves {
    Row row[4*M];
    unsigned mask[4*M];
    int k,edges;
    struct Choice{int a,b;Score s;} move[V];
    const Rooted *h;
    // For an internal host node i, d[i] counts subsets meeting both
    // children of the current opponent node. They either lie in one
    // host child, or split compatibly across the two host children.
    // c[i] also includes subsets in just one opponent child.
    int join(int l,int r,bool top=false){
        int u=top?k:k++;
        mask[u]=mask[l]|mask[r];
        for(int i=0;i<n;i++) row[u].c[i].s=mask[u]>>i&1;
        for(int i=n;i<h->k;i++){
            auto [a,b,m]=h->z[i];
            auto combine=[](const Count&x,const Count&y){
                return Count{0,0,x.s*y.p+x.p*y.s,x.s*y.t+x.p*y.p+x.t*y.s,
                        x.s*y.q+x.p*y.t+x.t*y.p+x.q*y.s};
            };
            auto x=combine(row[l].c[a],row[r].c[b]);
            auto y=combine(row[l].c[b],row[r].c[a]);
            auto &w=row[u].d[i],&e=row[u].d[a],&g=row[u].d[b];
            w.t=e.t+g.t+x.t+y.t;
            w.q=e.q+g.q+x.q+y.q;
            w.f=e.f+g.f+x.f+y.f;
            auto &c=row[u].c[i],&j=row[l].c[i],&v=row[r].c[i];
            c.s=j.s+v.s;
            c.p=c.s*(c.s-1)/2;
            c.t=j.t+v.t+w.t;
            c.q=j.q+v.q+w.q;
            c.f=j.f+v.f+w.f;
        }
        return u;
    }
    int down[V],a[V],b[V];
    int dfs(Tree&t,int v,int p){
        if(v<n)return down[v]=v;
        int x=-1,y=-1;
        for(int j=0;j<3;j++)if(t.adj[v][j]!=p){
            if(x<0)x=t.adj[v][j];else y=t.adj[v][j];
        }
        a[v]=x;b[v]=y;
        int i=dfs(t,x,v),j=dfs(t,y,v);
        return down[v]=join(i,j);
    }
    void visit(int v,int p,int other){
        auto &c=row[join(down[v],other,true)].c[h->k-1];
        move[edges++]={v,p,{c.f,c.q}};
        if(v<n)return;
        visit(a[v],v,join(other,down[b[v]]));
        visit(b[v],v,join(other,down[a[v]]));
    }
    void eval(Tree&t,int x){
        h=&host[x];k=n;edges=0;
        for(int i=0;i<n;i++){
            mask[i]=1u<<i;
            for(int j=n;j<h->k;j++) row[i].c[j].s=h->z[j].mask>>i&1;
        }
        int p=!x,v=t.adj[p][0];
        dfs(t,v,p);
        visit(v,p,p);
    }
    Score score(Tree t,int x){
        int v=t.adj[x][0];
        h=&host[x];k=n;
        for(int i=0;i<n;i++)
            for(int j=n;j<h->k;j++)row[i].c[j].s=h->z[j].mask>>i&1;
        auto &c=row[dfs(t,v,x)].c[h->k-1];
        return {c.f,c.q};
    }
    void init(){
        for(int i=0;i<n;i++){
            mask[i]=1u<<i;
            row[i].c[i].s=1;
        }
    }
} moves{};
string solve(const string &s,int rounds,int &steps){
    Tree h;h.read(s);
    for(int x=0;x<n;x++)host[x].init(h,x);
    steps=0;
    for(int r=0;r<rounds;r++){
        Tree t;t.randomize();
        vector<int> ord;
        for(int i=0;i<n;i++)ord.push_back(i);
        for(int j=0;j<35;j++){
            shuffle(ord.begin(),ord.end(),gen);
            bool ok=true;
            for(int x:ord){
                auto score=moves.score(t,x);
                if(!score.six && (j==0||gen()%4))continue;
                ok=false;
                int v=t.drop(x);
                moves.eval(t,x);
                int best=-1;
                double val=1e9;
                double temp=(j%10==9)?2.5:0.38;
                for(int i=0;i<moves.edges;i++){
                    auto [six,five]=moves.move[i].s;
                    double cost=six+0.025*five+temp*log(-log((gen()+0.5)/4294967296.));
                    if(cost<val){val=cost;best=i;}
                }
                auto m=moves.move[best];
                t.insert(v,x,m.a,m.b); steps++;
            }
            if(ok || all_of(ord.begin(),ord.end(),[&](int x){return moves.score(t,x).six==0;}))
                return t.encode(n);
        }
    }
    return "-";
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    n=stoi(argv[1]);int rounds=stoi(argv[2]);
    if(n!=18 && n!=19)return 1;
    moves.init();
    auto list=shapes();
    for(int i=0;i<(int)list.size();++i){
        gen.seed(i+1381);
        int steps;
        string res=solve(list[i],rounds,steps);
        // '*' requests an exhaustive positive check. Alone it says nothing.
        cout<<list[i]<<" "<<(res=="-"?"*":res)<<'\n';
    }
}
