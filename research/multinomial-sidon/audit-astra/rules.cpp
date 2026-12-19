// Compare the cyclic unit-propagation representation with full-rank booleans.
#include "core.hpp"
#include <random>
int main() {
    mt19937 rng(23843);
    for(int n=17;n<=20;n++) {
        ifstream input("values"+to_string(n));
        vector<U> a;
        for(U x;input>>x;) a.push_back(x);
        ensure(input.eof() && a.size()>128);
        auto f=collisions(a);
        for(int mode=0;mode<2;mode++) {
            vector<int> state(a.size(),-1);
            if(mode) simplify(f,state);
            vector<int> id(a.size(),-1);
            int m=0;
            for(size_t i=0;i<a.size();i++) if(state[i]==-1) id[i]=m++;
            Family g;
            for(auto e:f) {
                for(auto& i:e) {i=id[i];ensure(i>=0);}
                g.insert(e);
            }
            Solver search(m,g);
            int left=0,right=0;
            vector<vector<Edge>> at(m);
            for(const auto& e:g) {
                left=max(left,e[1]-e[0]);
                right=max(right,e.back()-e[1]);
                at[e[1]].push_back(e);
            }
            size_t checks=0;
            for(int it=0;it<512;it++) {
                // Permit even inconsistent decisions to stress the forced-mask updates.
                vector<int> keep(m),ban(m);
                for(auto& k:keep) k=it<2 ? it : int(rng()%100<unsigned(it%100));
                Wide kept=0,forced=0;
                for(int x=m-1;x>=0;x--) {
                    ensure(bool(forced&bit(x))==bool(ban[x]));
                    forced&=~bit(x);
                    kept&=~bit(x);
                    for(const Edge& e:at[x]) if(keep[x]) {
                        bool full=true;
                        for(size_t j=2;j<e.size();j++) full=full && keep[e[j]];
                        if(full) ban[e[0]]=1;
                    }
                    if(keep[x]) {
                        forced|=search.rule[x].apply(kept);
                        kept|=bit(x);
                    }
                    for(int y=max(0,x-127);y<x;y++) {
                        ensure(bool(forced&bit(y))==bool(ban[y]));
                        checks++;
                    }
                }
                ensure(!forced);
            }
            cout<<"OK n="<<n<<" reduced="<<mode<<" size="<<m<<" edges="<<g.size()<<" max_left="<<left
                <<" max_right="<<right<<" ban_bits="<<checks<<endl;
        }
    }
}
