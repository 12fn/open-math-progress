// Independent literal verifier. Build both line graphs and run BFS from every vertex.
// Fixed size limits keep even the sum over ordered pairs within int64_t.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I = int64_t;
using Rows = vector<vector<int>>;
void require(bool b) { if (!b) throw runtime_error("invalid certificate"); }
struct Graph {
    int n;
    vector<pair<int,int>> edges;
    explicit Graph(int m):n(m) {}
    void edge(int x,int y) {
        require(x!=y && edges.size()<1000000);
        edges.emplace_back(x,y);
    }
    Graph line() const {
        require(edges.size()<=120000);
        Graph g(edges.size());
        vector<vector<int>> incident(n);
        int k=0;
        for (auto [x,y]:edges) {
            for (int z:{x,y}) {
                for (int j:incident[z]) g.edge(j,k);
                incident[z].push_back(k);
            }
            k++;
        }
        return g;
    }
    I wiener() const {
        vector<int> ptr(n+1), to(2*edges.size());
        for(auto [x,y]:edges) { ++ptr[x+1]; ++ptr[y+1]; }
        for(int i=0;i<n;i++) ptr[i+1]+=ptr[i];
        auto pos=ptr;
        for(auto [x,y]:edges) { to[pos[x]++]=y; to[pos[y]++]=x; }
        I total=0;
        int bad=0;
        #pragma omp parallel reduction(+:total,bad)
        {
            vector<int> dist(n),q(n);
            #pragma omp for schedule(static)
            for(int s=0;s<n;s++) {
                fill(dist.begin(),dist.end(),-1);
                dist[s]=0;
                q[0]=s;
                int end=1;
                for(int i=0;i<end;i++) {
                    int u=q[i];
                    int d=dist[u]+1;
                    for(int a=ptr[u];a<ptr[u+1];a++) {
                        int v=to[a];
                        if(dist[v]!=-1) continue;
                        q[end++]=v;
                        dist[v]=d;
                        total+=d;
                    }
                }
                bad+=(end!=n);
            }
        }
        require(!bad && total%2==0);
        return total/2;
    }
};
Graph build(const Rows& r) {
    Graph g(r.size());
    for(int i=0;i<int(r.size());i++) {
        if(i) g.edge(i-1,i);
        for(int l:r[i]) {
            int v=i;
            while(l--) {
                int t=g.n++;
                g.edge(v,t);
                v=t;
            }
        }
    }
    return g;
}
void verify(const char* path) {
    ifstream f(path);
    auto read=[&](I lo,I hi)->I {
        I a=0;
        require(bool(f>>a) && lo<=a && a<=hi);
        return a;
    };
    int b=read(1,200),D=read(3,60),N=read(1,120000),M=read(1,120000);
    I W=read(1,2000000000000000LL);
    Rows rows(b);
    int count=b;
    for(int i=0;i<b;++i) {
        int c=read(1,60);
        require(c+(i>0)+(i+1<b)>=3);
        while(c--) {
            int h=read(1,120000);
            count+=h;
            require(count<=N);
            rows[i].push_back(h);
        }
    }
    int fields=read(0,10);
    vector<I> extra;
    for(int j=0;j<fields;j++) extra.push_back(read(-1000,1000));
    f >> ws;
    require(f.eof() && count==N);
    Graph T=build(rows);
    vector<int> ds(N);
    for(auto [i,j]:T.edges) { ds[i]++; ds[j]++; }
    require(*max_element(ds.begin(),ds.end())==D);
    if(!fields) {
        require(b>=4 && D>=10 && rows.front().front()==1 && rows.back().back()==1);
        for(int i=0;i<b;i++) require(ds[i]==(i==2?D:3));
    } else {
        require(fields==10 && N<=100 && b<=3);
    }
    Graph U=T.line().line();
    require(U.n==M && T.wiener()==W && U.wiener()==W);
    if(fields) {
        auto diff=[&](int x,int y)->I {
            Rows r=rows;
            bool first=true;
            for(auto& row:r) for(auto& h:row) { h+=first?x:y; first=false; }
            Graph g=build(r);
            return 2*(g.line().line().wiener()-g.wiener());
        };
        I x=diff(1,0),y=diff(0,1);
        I A=(diff(2,0)-2*x)/2,B=(diff(1,1)-x-y)/2,C=(diff(0,2)-2*y)/2;
        I F=x-A,G=y-C,Z=B*B-A*C;
        I p=extra[8],q=extra[9];
        require(extra==vector<I>{A,B,C,F,G,Z,F,B*F-A*G,p,q});
        require(A>0 && B<0 && Z>0 && F>0 && extra[7]>0);
        require(p>1 && q>0 && p*p-Z*q*q==1);
        for(int a=0;a<=2;a++) for(int b0=0;b0<=2;b0++)
            require(diff(a,b0)==A*a*a+2*B*a*b0+C*b0*b0+F*a+G*b0);
    }
    cout<<"BFS OK "<<path<<"  "<<D<<" "<<N<<" "<<M<<" "<<W<<endl;
}
int main(int argc,char** argv) {
    try {
        require(argc>=2);
        for(int i=1;i<argc;i++) verify(argv[i]);
    } catch(const exception& e) {
        cerr<<"REJECT "<<e.what()<<endl;
        return 1;
    }
}
