// Lower bounds for two fixed alphabets. Build every outgoing choice,
// then certify a potential by checking all edges in a separate pass.
// Pages 0,1,2 have type A, all others type B. Last entry is the hole.
#include <algorithm>
#include <array>
#include <cassert>
#include <deque>
#include <iostream>
#include <numeric>
#include <string_view>
#include <unordered_map>
#include <vector>
using namespace std;

template<int M, int N> struct Test {
    // M pages, N full placements up to slot order within pools.
    static constexpr int a = M-4; // number of A slots
    static constexpr int b = a+1; // start of shared slots
    using Placement = array<int,M>;
    using State = array<unsigned char,N+1>; // work, then online hole type
    struct Hash {
        size_t operator()(const State &x) const {
            return hash<string_view>()(string_view((const char*)x.data(),x.size()));
        }
    };
    struct Choice { int type; array<int,N> rename; };
    struct Row { int d, count; array<int,4> next; };
    vector<Placement> cfg;
    array<Placement,2> base;
    array<vector<Choice>,2> choices;
    int dist[N][N];

    static int type(int x) { return x>=3; }
    static bool allowed(int j,int p) {
        return j>=b || type(p)==(j==a);
    }
    static Placement order(Placement c) {
        if(a==2 && c[0]>c[1]) swap(c[0],c[1]);
        if(c[b]>c[b+1]) swap(c[b],c[b+1]);
        return c;
    }
    void prepare() {
        Placement c;
        iota(c.begin(),c.end(),0);
        do {
            bool ok=true;
            for(int j=0;j<b;j++) ok &= allowed(j,c[j]);
            if(ok && order(c)==c) cfg.push_back(c);
        } while(next_permutation(c.begin(),c.end()));
        assert(cfg.size()==N);
        // Minimum physical distance: keep each page in its pool if possible.
        for(int i=0;i<N;i++) for(int j=0;j<N;j++){
            int d=0;
            for(int h=0;h<M-1;h++) {
                int l=find(cfg[j].begin(),cfg[j].end(),cfg[i][h])-cfg[j].begin();
                auto pool=[](int pos){return pos<a ? 0 : pos==a ? 1 : pos<M-1 ? 2 : 3;};
                d+=pool(l)!=pool(h);
            }
            dist[i][j]=d;
        }
        for(int t:{0,1}){
            auto it=find_if(cfg.begin(),cfg.end(),[t](Placement x){return type(x.back())==t;});
            assert(it!=cfg.end());
            base[t]=*it;
        }
        for(int t:{0,1}) {
            for(int j=0;j<M-1;j++) if(allowed(j,base[t].back())) {
                c=base[t];
                swap(c[j],c.back());
                c=order(c);
                Choice move{};
                move.type=type(c.back());
                // One bijection per eviction suffices. The shared type
                // counts are determined by the type of the new hole.
                Placement f;
                for(int h=0;h<M;h++) {
                    f[c[h]]=base[move.type][h];
                    assert(type(c[h])==type(f[c[h]]));
                }
                for(int i=0;i<N;i++) {
                    auto u=cfg[i];
                    for(int &p:u) p=f[p];
                    move.rename[i]=find(cfg.begin(),cfg.end(),order(u))-cfg.begin();
                    assert(move.rename[i]<N);
                }
                auto test=move.rename;
                sort(test.begin(),test.end());
                for(int i=0;i<N;i++) assert(test[i]==i);
                choices[t].push_back(move);
            }
            assert(choices[t].size()==size_t(2+(t?1:a)));
        }
    }
    void run(int num,int den) {
        prepare();
        deque<Row> graph;
        deque<State> data;
        unordered_map<State,int,Hash> ids;
        ids.reserve(M==6 ? 6500000 : 150000);
        auto id=[&](State x){
            auto [it,fresh]=ids.emplace(x,int(data.size()));
            if(fresh) data.push_back(x);
            return it->second;
        };
        for(int t:{0,1}) { State s{}; s.back()=t; id(s); }
        for(size_t r=0;r<data.size();r++){
            assert(data.size()<7000000);
            const State &x=data[r];
            int t=x.back(), p=base[t].back();
            int w[N];
            fill_n(w,N,100);
            for(int i=0;i<N;i++) if(cfg[i].back()!=p)
                for(int j=0;j<N;j++) w[j]=min(w[j],x[i]+dist[i][j]);
            Row row{};
            row.d=*min_element(w,w+N);
            assert(0<=row.d && row.d<M);
            for(const auto &move:choices[t]){
                State y{};
                y.back()=move.type;
                for(int j=0;j<N;j++){
                    assert(w[j]-row.d<M);
                    y[move.rename[j]]=w[j]-row.d;
                }
                row.next[row.count++]=id(y);
            }
            graph.push_back(row);
        }
        vector<int> h(graph.size());
        for(int pass=0;pass<100;pass++){
            bool changed=false;
            for(int i=int(graph.size())-1;i>=0;i--){
                const Row &row=graph[i];
                for(int j=0;j<row.count;j++){
                    int need=h[row.next[j]]+num*row.d-den;
                    assert(need<10000);
                    if(h[i]<need){h[i]=need;changed=true;}
                }
            }
            if(!changed) break;
        }
        assert(!h[0] && !h[1]);
        size_t edges=0;
        for(size_t i=0;i<graph.size();i++){
            const Row &row=graph[i];
            assert(h[i]>=0);
            for(int j=0;j<row.count;j++){
                assert(h[i]+den>=h[row.next[j]]+num*row.d);
                edges++;
            }
        }
        cout<<"PASS "<<M<<" pages, "<<N<<" placements, "<<graph.size()
            <<" states, "<<edges<<" edges, lower bound "<<num<<"/"<<den<<endl;
    }
};
int main(){
    Test<5,18>().run(4,1);
    Test<6,27>().run(89,18);
}
