// C++17. Exact finite checks independent of the host search.
// Run in this directory, assertions enabled.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using Edge = pair<int,int>;
using Graph = vector<Edge>;
using Mask = unsigned long long;
int k, N;
Mask edge_bit(int x,int y) { return 1ULL << (8*x+y); }

// A host stores for each k-subset the red edges, pulled back to [k].
// Bit i of bad[e] means subset i would fail on target edge e.
struct Host {
    vector<Mask> bad[64];
    int blocks;
    explicit Host(const string &word, bool cycle=false) {
        bool blue[15][15]={};
        int p=0;
        for(int x=0;x<N;x++) for(int y=x+1;y<N;y++){
            if(cycle) {
                int d=abs(word.at(x)-word.at(y));
                blue[x][y]=(d==2 || d==3);
            } else {
                char c=word.at(p++);
                assert(c=='0'||c=='1');
                blue[x][y]=(c=='1');
            }
            for(int z=0;z<x;z++)
                assert(!(blue[z][x] && blue[z][y] && blue[x][y]));
        }
        assert((int)word.size()==(cycle?N:p));
        int i=0;
        for(int sub=0;sub<(1<<N);sub++) if(__builtin_popcount(sub)==k){
            int v[8],m=0;
            for(int x=0;x<N;x++) if(sub>>x&1) v[m++]=x;
            for(int x=0;x<k;x++) for(int y=x+1;y<k;y++){
                auto &b=bad[8*x+y];
                if(i%64==0) b.push_back(0);
                if(blue[v[x]][v[y]]) b.back() |= 1ULL<<(i%64);
            }
            i++;
        }
        blocks=(i+63)/64;
        if(i%64) for(auto &b:bad) if(!b.empty()) b.back()|=~0ULL<<(i%64);
    }
    bool avoids(const Graph &g) const {
        const Mask *list[8];
        int m=0;
        for(auto [x,y]:g) list[m++]=bad[8*x+y].data();
        for(int i=0;i<blocks;i++){
            Mask excluded=0;
            for(int j=0;j<m;j++) excluded |= list[j][i];
            if(~excluded) return false;
        }
        return true;
    }
};

void base_cases(){
    k=5;N=9;
    Host h("011442234",true);
    assert(h.avoids({{0,3},{1,4},{1,2},{1,3}}));
    assert(h.avoids({{0,3},{1,4},{1,2},{2,3}}));
    k=6;N=11;
    assert(Host("01114422334",true).avoids({{0,4},{1,5},{1,2},{1,4},{3,4}}));
    cout<<"three small five-cycle checks passed\n";
}

Graph tree(int code){
    // Decode the base-k digits as a Prüfer word.
    int deg[8],word[8];
    fill(deg,deg+k,1);
    for(int j=0;j<k-2;j++) {word[j]=code%k;code/=k;deg[word[j]]++;}
    Graph g;
    for(int j=0;j<k-2;j++){
        int x=find(deg,deg+k,1)-deg, y=word[j];
        g.push_back(minmax(x,y)); deg[x]--;deg[y]--;
    }
    int x=find(deg,deg+k,1)-deg;
    g.emplace_back(x,find(deg+x+1,deg+k,1)-deg);
    return g;
}
void negative(){
    vector<Host> hosts;
    ifstream in("hosts"+to_string(k));string w;
    while(in>>w)hosts.emplace_back(w);
    vector<int> order;
    for(int i=0;i<(int)hosts.size();i++) order.push_back(i);
    int total=1,checked=0,stars=0;
    for(int i=0;i<k-2;i++) total*=k;
    for(int code=0;code<total;code++){
        Graph g=tree(code);
        int r=k,s=-1;
        bool ends=false;
        for(auto [x,y]:g){
            if(x==0)r=min(r,y);
            if(y==k-1)s=max(s,x);
            if(x==0 && y==k-1)ends=true;
        }
        if(ends || r<=s)continue;
        assert(s>0 && r<k-1);
        Mask edges=0,ds=edge_bit(s,r);
        for(auto [x,y]:g)edges|=edge_bit(x,y);
        for(int i=0;i<s;i++)ds|=edge_bit(i,r);
        for(int i=r+1;i<k;i++)ds|=edge_bit(s,i);
        if(r==s+1 && ds==edges){stars++;continue;}
        int idx=0;
        while(idx<(int)order.size()&&!hosts[order[idx]].avoids(g))idx++;
        assert(idx<(int)order.size());
        swap(order[0],order[idx]);
        checked++;
    }
    assert(stars==k-3);
    cout<<k<<" vertices, "<<total<<" trees, "<<stars<<" proper crossing double-stars, "
        <<checked<<" exclusions, "<<hosts.size()<<" hosts\n";
}

// No-blue-triangle clauses and no-red-copy clauses, at most 105 host edges.
using Bits=__uint128_t;
vector<Bits> triangles,copies;
long nodes;
bool avoidable(Bits red,Bits blue){
    nodes++;
    Bits choice=0;
    while(true){
        Bits assigned=red|blue;
        int shortest=100;
        for(Bits m:copies) if(!(m&blue)){
            Bits avail=m&~red;
            if(!avail)return false;
            if(!(avail&(avail-1)))blue|=avail;
            else {
                int len=__builtin_popcountll(avail)+__builtin_popcountll(avail>>64);
                if(len<shortest){shortest=len;choice=avail&-avail;}
            }
        }
        for(Bits m:triangles) if(!(m&red)){
            Bits avail=m&~blue;
            if(!avail)return false;
            if(!(avail&(avail-1)))red|=avail;
        }
        if(assigned==(red|blue)){
            if(shortest==100)return true;
            break;
        }
    }
    return avoidable(red,blue|choice)||avoidable(red|choice,blue);
}
void positive(){
    Bits bit[15][15]; int p=0;
    triangles.clear();
    for(int x=0;x<N;x++) for(int y=x+1;y<N;y++){
        bit[x][y]=Bits(1)<<p++;
        for(int z=0;z<x;z++)triangles.push_back(bit[z][x]|bit[x][y]|bit[z][y]);
    }
    for(int a=1;a<=(k-2)/2;a++){
        copies.clear();
        for(int sub=0;sub<(1<<N);sub++) if(__builtin_popcount(sub)==k){
            int v[8],m=0;
            for(int x=0;x<N;x++)if(sub>>x&1)v[m++]=x;
            Bits mask=bit[v[a]][v[a+1]];
            for(int i=0;i<a;i++)mask|=bit[v[i]][v[a+1]];
            for(int i=a+2;i<k;i++)mask|=bit[v[a]][v[i]];
            copies.push_back(mask);
        }
        nodes=0;
        assert(!avoidable(0,0));
        cout<<"  3-good D("<<a<<","<<k-2-a<<"), "<<nodes<<" search nodes\n";
    }
}
int main(){
    base_cases();
    for(k=4;k<=8;k++){
        N=2*k-1;
        negative();
        positive();
    }
}
