// Independent verifier. No generator calls, shared headers or external graph libraries.
// Compile with C++17. Input on stdin is the decompressed certificate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <numeric>
#include <fstream>
using namespace std;
using Word=uint32_t;
using U=uint64_t;
using Z=int64_t;
constexpr int N=24, minCycle=8;
void check(bool ok, const char* why){if(!ok)throw runtime_error(why);}
int pop(Word x){return __builtin_popcount(x);}
int low(Word x){check(x!=0,"empty vertex mask");return __builtin_ctz(x);}
Word mask(int i){return Word(1)<<i;}

struct Graph {
    int n=0;
    Word row[N]={};
    void link(int i,int j){
        check(i!=j && !(row[i]&mask(j)), "bad link");
        row[i]|=mask(j);row[j]|=mask(i);
    }
    int fresh(){check(n<N,"out of room");return n++;}
    void ring(int length){
        int start=n;
        for(int j=0;j<length;j++)fresh();
        for(int j=start;j<n;j++)link(j,j+1==n?start:j+1);
    }
    Word expand(Word S)const{
        Word out=0;
        for(;S;S&=S-1)out|=row[low(S)];
        return out;
    }
    // For a fixed source, assign distances and detect shortest cycles by
    // nontree edges of BFS (vertices of equal or successive depths).
    int distances(int source,int *dist)const{
        int queue[N]={source},tail=1,shortest=N+1;
        fill(dist,dist+n,-1);
        dist[source]=0;
        for(int pos=0;pos<tail;++pos){
            int u=queue[pos];
            for(Word t=row[u];t;t&=t-1){
                int v=low(t);
                if(dist[v]<0){
                    dist[v]=dist[u]+1;
                    queue[tail++]=v;
                }else if(dist[v]>=dist[u]){
                    shortest=min(shortest,dist[u]+dist[v]+1);
                }
            }
        }
        check(tail==n,"disconnected");
        return shortest;
    }
    int girth()const{
        int g=N+1,d[N];
        for(int s=0;s<n;++s)g=min(g,distances(s,d));
        return g;
    }
};

// Distance shells provide filters only. Arithmetic wraps on purpose.
struct Item {
    Graph G;
    U colour[N]={},key=0;
    bool seen=false;
    explicit Item(const Graph& g):G(g){
        Word cubic=0;
        for(int i=0;i<g.n;i++)if(pop(g.row[i])==3)cubic|=mask(i);
        for(int u=0;u<g.n;u++){
            U h=1;
            Word wave=mask(u),visited=0;
            while(wave){
                h=769*h+25*pop(wave)+pop(wave&cubic);
                visited|=wave;
                wave=g.expand(wave)&~visited;
            }
            colour[u]=h;
            key+=h*(h^0xb5ad4eceda1ce2a9ULL);
        }
    }
    bool extend(const Item& b,int* f,Word used,Word avail)const{
        if(!avail)return true;
        int u=used?low(G.expand(used)&avail):0;
        Word choices=mask(G.n)-1,adj=G.row[u]&used;
        for(Word w=used;w;w&=w-1){
            int v=low(w);
            choices &= (adj&mask(v))?b.G.row[f[v]]:~b.G.row[f[v]];
            choices &= ~mask(f[v]);
        }
        for(;choices;choices&=choices-1){
            int v=low(choices);
            if(colour[u]!=b.colour[v])continue;
            f[u]=v;
            if(extend(b,f,used|mask(u),avail^mask(u)))return true;
        }
        return false;
    }
    bool same(const Item& b)const{
        int f[N];
        return G.n==b.G.n && extend(b,f,0,mask(G.n)-1);
    }
};
using Bin=unordered_multimap<U,Item>;
Bin stage[N+1][N+1]; // order, number of cubic vertices
Item* findMatch(Bin& candidates,const Item& test){
    auto r=candidates.equal_range(test.key);
    for(auto it=r.first;it!=r.second;++it)
        if(test.same(it->second))return &it->second;
    return nullptr;
}
void remember(const Graph& g,int t){
    check(t<=g.n,"degree count overflow");
    Bin& candidates=stage[g.n][t];
    Item item(g);
    if(!findMatch(candidates,item))candidates.emplace(item.key,item);
}
void children(const Graph& g,int t){
    int d[N];
    for(int u=0;u<g.n;u++)if(pop(g.row[u])==2){
        g.distances(u,d);
        for(int v=u+1;v<g.n;v++)if(pop(g.row[v])==2){
            // Path u -- ... -- v, k internal vertices.
            Graph path=g;
            int a=u;
            for(int k=0;;k++){
                if(k+1+d[v]>=minCycle){
                    Graph h=path;
                    h.link(a,v);
                    remember(h,t+2);
                }
                if(path.n==N)break;
                int b=path.fresh();
                path.link(a,b);
                a=b;
            }
        }
        // Stem with k internal vertices, then disjoint ring.
        for(int k=0;g.n+k+minCycle<=N;k++){
            Graph stem=g;
            int a=u;
            for(int j=0;j<k;j++){
                int b=stem.fresh();
                stem.link(a,b);
                a=b;
            }
            for(int len=minCycle;stem.n+len<=N;len++){
                Graph h=stem;
                h.ring(len);
                h.link(a,stem.n);
                remember(h,t+2);
            }
        }
    }
}
void reconstruct(){
    for(int n=minCycle;n<=N;n++){
        Graph ring;
        ring.ring(n);
        remember(ring,0);
        for(int t=0;t<=n;t+=2)
            for(const auto& x:stage[n][t])children(x.second.G,t);
    }
}

// Bareiss elimination on adjacency matrix with optional principal deletion.
Z determinant(const Graph& g,int omit){
    Z a[N][N];
    int m=g.n-(omit<g.n);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)
        a[i][j]=(g.row[i+(i>=omit)]>>(j+(j>=omit)))&1;
    Z prev=1,sign=1;
    for(int k=0;k<m-1;k++){
        int r=k;
        while(r<m && a[r][k]==0)++r;
        if(r==m)return 0;
        if(r!=k){
            for(int j=k;j<m;j++)swap(a[k][j],a[r][j]);
            sign=-sign;
        }
        Z pivot=a[k][k];
        for(int i=k+1;i<m;i++)for(int j=k+1;j<m;j++){
            Z z=pivot*a[i][j]-a[i][k]*a[k][j];
            check(z%prev==0,"inexact division");
            a[i][j]=z/prev;
        }
        prev=pivot;
    }
    return sign*a[m-1][m-1];
}
Z classify(const Graph& g){
    if(determinant(g,g.n))return 0;
    Z det=0;
    for(int i=0;i<g.n;i++){
        det=determinant(g,i);
        if(!det)return 0;
    }
    return det;
}

Graph read6(const string& code){
    Graph g;
    check(!code.empty(),"missing graph6");
    g.n=int(code[0])-63;
    check(g.n>=21 && g.n<=N,"order");
    int l=g.n*(g.n-1)/2;
    check(int(code.size())==1+(l+5)/6,"graph6 length");
    int i=0,j=1;
    for(size_t k=1;k<code.size();++k){
        int a=code[k]-63;
        check(a>=0 && a<64,"graph6 alphabet");
        for(int power=32;power;power/=2){
            if(a&power){
                check(j<g.n,"graph6 padding");
                g.link(j,i);
            }
            if(++i==j){++j;i=0;}
        }
    }
    return g;
}
long totals[N+1][N+1][N+1][2];
void verify(const string& line){
    istringstream in(line);
    string code;
    int s,t;
    check(bool(in>>code>>s>>t),"header");
    Graph g=read6(code);
    int cubic=0;
    for(int i=0;i<g.n;i++){
        int d=pop(g.row[i]);
        check(d==2 || d==3,"degrees");
        cubic+=d==3;
    }
    check(cubic==t,"cubic count");
    check(s>=minCycle && s<=g.n && s==g.girth(),"girth");
    Item* item=findMatch(stage[g.n][t],Item(g));
    check(item,"absent in independent enumeration");
    check(!item->seen,"duplicate class");
    item->seen=true;
    Z det=classify(g);
    totals[g.n][s][t][0]++;
    if(det){
        totals[g.n][s][t][1]++;
        Z co,x[N],divisor=0;
        check(bool(in>>co) && co==det,"principal determinant");
        for(int i=0;i<g.n;++i){
            check(bool(in>>x[i]) && x[i] && x[i]>=-531441 && x[i]<=531441,"vector entry");
            divisor=gcd(divisor,x[i]);
        }
        check(divisor==1 && x[g.n-1]>0,"normalization");
        for(int i=0;i<g.n;++i){
            Z z=0;
            for(Word w=g.row[i];w;w&=w-1)z+=x[low(w)];
            check(z==0,"kernel");
        }
    }
    in>>ws;
    check(in.eof(),"trailing data or false positive");
}

int main(int argc,char**argv){
    long where=0;
    try{
        check(argc==2,"usage: ./check counts.tsv < decompressed");
        reconstruct();
        cerr<<"Independent generation complete\n";
        string line;
        while(getline(cin,line)){++where;verify(line);}
        check(cin.eof(),"read error");
        for(int n=21;n<=N;n++)for(auto& b:stage[n])
            for(auto &r:b)check(r.second.seen,"omitted class");
        ifstream claims(argv[1]);
        check(bool(claims),"missing counts");
        ostringstream table;
        table<<"n\tgirth\tcubic\tcandidates\tnuts\n";
        cout<<"n  candidates>=8  candidates>=9  nuts>=8  nuts>=9  nuts=8  nuts=9  nuts>=10\n";
        for(int n=21;n<=N;n++){
            long all=0,higher=0,eight=0,nine=0,ten=0;
            for(int s=minCycle;s<=n;s++)for(int t=0;t<=n;t++){
                const auto& row=totals[n][s][t];
                if(!row[0])continue;
                table<<n<<'\t'<<s<<'\t'<<t<<'\t'<<row[0]<<'\t'<<row[1]<<'\n';
                all+=row[0];
                if(s>=9)higher+=row[0];
                (s==8?eight:s==9?nine:ten)+=row[1];
            }
            cout<<n<<"  "<<all<<"  "<<higher<<"  "<<(eight+nine+ten)<<"  "<<(nine+ten)<<"  "<<eight<<"  "<<nine<<"  "<<ten<<'\n';
        }
        ostringstream supplied;
        supplied<<claims.rdbuf();
        check(table.str()==supplied.str(),"counts table");
        cout<<"VERIFIED "<<where<<" classes\n";
    }catch(const exception& e){
        cerr<<"REJECT after "<<where<<" records: "<<e.what()<<'\n';
        return 1;
    }
}
