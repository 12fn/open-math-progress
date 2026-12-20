// Exact vertical search with optional horizontal continuation.
// g++ -O3 -std=c++17 -Wall -Wextra ordered.cpp -o ordered
// ./ordered K M W [first_H [last_H]]
// First solve P_W exactly by sorting all vertex-label pairs by (label,vertex).
// If height bounds are given, enumerate *all* those sorted words in each
// requested alphabet [0,H). From each word keep extending the path to the
// right. max = exhaustion. at_least = witness alone. W <= 10, H < 128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = unsigned __int128;
using Byte = uint8_t;
using Profile = array<Byte,10>;
using Trans = array<array<unsigned,8>,10>;

struct Search {
    const int k,m,w;
    array<int,11> place{};
    vector<Profile> states;
    vector<Trans> go;
    vector<Byte> table;
    int N,base;
    Search(int k,int m,int w) : k(k),m(m),w(w) {
        base = m+1;
        place[0] = 1;
        for(int i=1;i<=w;i++){
            if(place[i-1] > 30000000/base) throw runtime_error("table cap");
            place[i]=place[i-1]*base;
        }
        // Relative to the time of the previous pair, d[x] gives the
        // earliest allowed time of a new pair at vertex x. Include the
        // tie break x increasing. Delay profiles depend only on past pairs.
        map<Profile,int> id;
        Profile zero{};
        states.push_back(zero);
        id[zero]=0;
        for(size_t i=0;i<states.size();++i) {
            auto d=states[i];
            Trans t{};
            for(int x=0;x<w;++x) {
                for(int y=d[x];y<=k+1;++y) {
                    Profile nxt{};
                    for(int j=0;j<w;++j)
                        nxt[j]=max({int(d[j])-y, k+1-abs(x-j), int(j<x)});
                    auto ins=id.emplace(nxt,int(states.size()));
                    if(ins.second) states.push_back(nxt);
                    t[x][y]=ins.first->second;
                }
            }
            go.push_back(t);
        }
        N=int(states.size());
        long long size=1LL*place[w]*N;
        if(size>1200000000) throw runtime_error("table cap");
        table.resize(size);
        // Indices (multiset of vertices remaining, delay profile).
        // For any given order moving its first pair to the earliest allowed
        // time only relaxes all later lower bounds. Thus that one time per
        // choice of vertex suffices to compute the optimum.
        fill_n(table.begin(),N,Byte(1)); // last time + 1 row is needed
        for(int index=1;index<place[w];index++) {
            int active[10],cnt=0;
            for(int x=0;x<w;x++) if(index/place[x]%base) active[cnt++]=x;
            int off=index*N;
            for(int s=0;s<N;s++) {
                int best=255;
                for(int j=0;j<cnt;j++) {
                    int x=active[j], y=states[s][x];
                    int val=y+table[off-place[x]*N+go[s][x][y]];
                    if(val<best) best=val;
                }
                table[off+s]=Byte(best);
            }
        }
    }
    int height() const {return table[(place[w]-1)*N];}
    void minimum() {
        if(height()>=128) throw runtime_error("beyond supported height");
        int left=place[w]-1, s=0, at=0;
        vector<U> best(w);
        while(left) {
            int x=0;
            for(;x<w;x++) {
                if(!(left/place[x]%base)) continue;
                int y=states[s][x], z=go[s][x][y];
                if(table[left*N+s]!=y+table[(left-place[x])*N+z]) continue;
                left-=place[x];
                s=z;
                at+=y;
                best[x]|=U(1)<<at;
                break;
            }
            if(x==w) throw runtime_error("unreachable minimum");
        }
        cout<<k<<' '<<m<<' '<<w<<" min_span "<<height()-1<<' '<<N;
        output(best);
    }

    static int low(U a) {
        return uint64_t(a) ? __builtin_ctzll(uint64_t(a)) :
            64+__builtin_ctzll(uint64_t(a>>64));
    }
    static void output(const vector<U> &cols) {
        for(U a:cols) {
            cout<<' ';
            for(;a;a&=a-1) {
                cout<<low(a);
                if(a&(a-1)) cout<<',';
            }
        }
        cout<<endl;
    }
    int H,cap;
    uint64_t prefixes;
    vector<U> path, best;
    U forbidden[128][7]{};

    bool append(U avail,int left,U col) {
        while(avail) {
            int y=low(avail);
            if(y+(left-1)*(k+1)>=H) break;
            U b=col | (U(1)<<y);
            avail&=avail-1;
            if(left==1) {
                path.push_back(b);
                if(extend()) return true;
                path.pop_back();
            } else if(append(avail & (~U(0)<<(y+k+1)),left-1,b)) return true;
        }
        return false;
    }
    bool extend() {
        if(path.size()>best.size()) {
            best=path;
            if(int(best.size())>=cap) return true;
        }
        U avail=(U(1)<<H)-1;
        for(int d=1;d<=k;d++) {
            for(U a=path[path.size()-d];a;a&=a-1)
                avail&=~forbidden[low(a)][d];
        }
        return append(avail,m,0);
    }
    bool words(int remaining,int s,int at) {
        if(!remaining) {
            prefixes++;
            return extend();
        }
        for(int x=0;x<w;x++) if(remaining/place[x]%base) {
            int next=remaining-place[x];
            for(int y=states[s][x];at+y<H;++y) {
                int z=go[s][x][min(y,k+1)];
                // Later placement cannot reduce absolute optimum finishing time.
                if(at+y+table[next*N+z]>H) break;
                path[x]|=U(1)<<(at+y);
                if(words(next,z,at+y)) return true;
                path[x]^=U(1)<<(at+y);
            }
        }
        return false;
    }
    void longest(int h) {
        if(w<k || h>=128 || h<height()) throw runtime_error("need W>=k and feasible H < 128");
        H=h;
        cap=k==4 ? 104*m+223 : 600*m+2268;
        path.assign(w,0);
        best.clear();
        prefixes=0;
        for(int a=0;a<H;a++) for(int d=1;d<=k;d++) {
            forbidden[a][d]=0;
            for(int b=0;b<H;b++) if(abs(a-b)+d<=k)
                forbidden[a][d]|=U(1)<<b;
        }
        bool cut=words(place[w]-1,0,0);
        cout<<k<<' '<<m<<' '<<H<<' '<<(cut?"at_least":"max")<<' '<<best.size()<<' '<<prefixes;
        output(best);
    }
};
#ifndef RECOUNT_ONLY
int main(int argc,char**argv){
    if(argc<4 || argc>6) throw invalid_argument("usage: ordered K M W [first_H [last_H]]");
    int k=stoi(argv[1]),m=stoi(argv[2]),w=stoi(argv[3]);
    if((k!=4 && k!=6)||m<1||m>12||w<1||w>10) throw invalid_argument("parameters");
    Search solver(k,m,w);
    solver.minimum();
    if(argc>4) {
        int lo=stoi(argv[4]),hi=argc>5?stoi(argv[5]):lo;
        if(lo==0) lo=solver.height(); // enumerate from the first feasible height
        for(int h=lo;h<=hi;h++) solver.longest(h);
    }
}
#endif
