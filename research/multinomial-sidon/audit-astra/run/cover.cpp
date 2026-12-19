// Exact minimum vertex cover in the hypergraph of sum collisions.
// Input: increasing text list of positive values from enumerate.py.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using namespace std;
using Edge = vector<int>;  // strictly increasing
using Family = set<Edge>;
using U = uint64_t;
using Wide = __uint128_t;
using Clock = chrono::steady_clock;
void ensure(bool ok) { if (!ok) throw runtime_error("invariant failed"); }

Family collisions(const vector<U>& a) {
    vector<tuple<U,int,int>> pairs;
    for(int i=0;i<(int)a.size();i++) {
        ensure(a[i]>0 && a[i]<=numeric_limits<U>::max()/2 && (!i||a[i]>a[i-1]));
        for(int j=0;j<=i;j++) pairs.emplace_back(a[i]+a[j],j,i);
    }
    sort(pairs.begin(),pairs.end());
    Family edges;
    for(size_t r=0;r<pairs.size();r++) {
        auto [s,i,j]=pairs[r];
        for(size_t l=r;l && get<0>(pairs[l-1])==s;l--) {
            auto [t,k,m]=pairs[l-1];
            Edge e{i,j,k,m};
            sort(e.begin(),e.end());
            e.erase(unique(e.begin(),e.end()),e.end());
            ensure(e.size()==3 || e.size()==4);
            edges.insert(e);
        }
    }
    return edges;
}

// Status: -1 undecided, 0 deleted, 1 retained.
void simplify(Family& f, vector<int>& status) {
    for(;;) {
        Family minimal;
        vector<Edge> common(status.size());
        vector<bool> used(status.size());
        // Supersets of smaller edges are redundant.
        for(const auto& e:f) {
            ensure(!e.empty());
            bool redundant=false;
            for(unsigned s=1;s+1<(1u<<e.size());s++) {
                Edge subset;
                for(unsigned j=0;j<e.size();j++) if((s>>j)&1) subset.push_back(e[j]);
                if(f.count(subset)) {redundant=true;break;}
            }
            if(redundant) continue;
            minimal.insert(e);
            for(int i:e) {
                Edge both;
                if(used[i]) set_intersection(e.begin(),e.end(),common[i].begin(),common[i].end(),back_inserter(both));
                else both=e;
                common[i]=both;
                used[i]=true;
            }
        }
        f.swap(minimal);
        int x=-1;
        if(!f.empty()) for(const auto& e:f) if(e.size()==1) {x=e[0]; status[x]=0;break;}
        if(x<0) for(int i=0;i<(int)status.size();i++) {
            // If every edge at i contains h != i, exchange deletion of i for deletion of h.
            if(status[i]==-1 && common[i].size()!=1) {x=i;status[x]=1;break;}
        }
        if(x<0) return;
        Family updated;
        for(Edge e:f) {
            auto p=find(e.begin(),e.end(),x);
            if(p!=e.end()) {
                if(status[x]==0) continue;
                e.erase(p);
            }
            updated.insert(e);
        }
        f.swap(updated);
    }
}

// For y < x < ... in a hyperedge, retaining x forces deletion of y
// when all vertices above x in the edge have already been retained.
// Absolute ranks modulo 128 are safe within either one-sided window.
Wide bit(int i) {return Wide(1)<<(i%128);}
struct Rule {
    struct Small { U need, force; };
    vector<Small> near[2][2];
    vector<pair<Wide,Wide>> mixed;
    void add(Wide need, int y) {
        int bank=(y%128)/64;
        U force=U(1)<<(y%64);
        if(!(need>>64)) near[bank][0].push_back({U(need),force});
        else if(!U(need)) near[bank][1].push_back({U(need>>64),force});
        else mixed.emplace_back(need,bit(y));
    }
    Wide apply(Wide kept) const {
        Wide out=0;
        for(int b=0;b<2;b++) {
            U w=0;
            for(int c=0;c<2;c++) {
                U v=U(kept>>(c*64));
                for(auto r:near[b][c]) w|=((r.need&v)==r.need ? r.force : 0);
            }
            out|=Wide(w)<<(b*64);
        }
        for(const auto& p:mixed) if((p.first&kept)==p.first) out|=p.second;
        return out;
    }
};

struct Solver {
    vector<Rule> rule;
    vector<int> dp,sol;
    U nodes=0;
    explicit Solver(int m,const Family& f) : rule(m), dp(m+1), sol(m) {
        for(const Edge &e:f) {
            int x=e[1], y=e[0];
            ensure(x-y<128 && e.back()-x<128);
            Wide cond=0;
            for(size_t j=2;j<e.size();j++) cond|=bit(e[j]);
            rule[x].add(cond,y);
        }
    }
    // Cover remaining active edges on 0..m-1 with <= budget deletions.
    bool branch(int m,int budget,Wide kept,Wide forced) {
        ++nodes;
        while(m>0) {
            if(dp[m]>budget) return false;
            int i=--m;
            Wide pos=bit(i);
            kept&=~pos;
            if(!(forced&pos)) {
                if(branch(m,budget,kept|pos,forced|rule[i].apply(kept))) {
                    sol[i]=1;
                    return true;
                }
            }
            // Delete i and discharge any corresponding unit clause.
            forced&=~pos;
            --budget;
            sol[i]=0;
        }
        return budget>=0;
    }
    int solve() {
        auto start=Clock::now();
        for(int i=0;i<(int)rule.size();i++) {
            auto t=Clock::now();
            U before=nodes;
            // dp[i] is exact on [0,i); deletion of i always costs at most one extra.
            // Save old optimum to extend with a deletion if no same-cost solution exists.
            vector<int> saved=sol;
            if(branch(i,dp[i],bit(i),rule[i].apply(0))) {
                dp[i+1]=dp[i];
                sol[i]=1;
            } else {
                dp[i+1]=dp[i]+1;
                sol=saved;
                sol[i]=0;
            }
            ensure(count(sol.begin(),sol.begin()+i+1,0)==dp[i+1]);
            cout << "m " << i+1 << " cost " << dp[i+1] << " nodes " << nodes-before
                 << " sec " << chrono::duration<double>(Clock::now()-t).count()
                 << " total " << chrono::duration<double>(Clock::now()-start).count() << endl;
        }
        return dp.back();
    }
};
int main(int argc,char **argv) {
    ensure(argc==2);
    ifstream in(argv[1]);
    vector<U> a;
    for(U x;in>>x;) a.push_back(x);
    ensure(in.eof() && !a.empty() && a.size()<1000);
    auto f=collisions(a);
    size_t n=a.size();
    cout<<"input "<<argv[1]<<" universe "<<n<<" edges "<<f.size()<<endl;
    vector<int> state(n,-1);
    simplify(f,state);
    vector<int> id(n,-1);
    int m=0;
    for(int i=0;i<int(n);i++) if(state[i]<0) id[i]=m++;
    Family reduced;
    for(Edge e:f) {
        for(int& i:e) {i=id[i];ensure(i>=0);}
        reduced.insert(e);
    }
    int fixed=count(state.begin(),state.end(),0);
    cout<<"reduced "<<m<<" edges "<<f.size()<<" fixed_keep "<<n-m-fixed<<" fixed_delete "<<fixed<<endl;
    Solver search(m,reduced);
    int cost=search.solve()+fixed;
    for(int i=0;i<int(n);i++) if(state[i]<0) state[i]=search.sol[id[i]];
    set<U> sums;
    cout << "witness";
    for(size_t i=0;i<n;i++) if(state[i]) {
        cout << ' ' << a[i];
        for(size_t j=0;j<=i;j++) if(state[j]) ensure(sums.insert(a[i]+a[j]).second);
    }
    ensure(count(state.begin(),state.end(),0)==cost);
    cout<<"\nOPTIMAL input "<<argv[1]<<" min_delete "<<cost<<" max_keep "<<n-cost<<" excluded "<<n-cost+1
        <<" nodes "<<search.nodes<<" witness_sums "<<sums.size()<<endl;
}
