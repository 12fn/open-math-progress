// Independent certifier for the maximum with the first Hadamard prescribed.
// GNU C++20 (uses libstdc++'s bitset::_Find_first).
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Row = array<int,36>;
using Frame = array<Row,36>;
using Mask = bitset<512>;
void require(bool ok, const char* msg) {
    if (!ok) throw runtime_error(msg);
}
int dot(const Row& u, const Row& v) {
    int s = 0;
    for (int i=0; i<36; ++i) s += u[i]*v[i];
    return s;
}

// Compute [I | M] from the first matrix. Require the indicated pivot positions.
Frame reduce(Frame B) {
    for (auto& r : B) for (auto& x : r) x = (3+x)%3;
    for (int j=0; j<18; ++j) {
        int i=j;
        while (i<36 && !B[i][j]) ++i;
        require(i<36,"pivot");
        swap(B[j],B[i]);
        if (B[j][j]==2) for (auto& x : B[j]) x = 2*x%3;
        for (i=0; i<36; ++i) if (i!=j) {
            int a = 3-B[i][j];
            for (int k=0; k<36; ++k) B[i][k] = (B[i][k]+a*B[j][k])%3;
        }
    }
    for (int i=18; i<36; ++i) require(B[i]==Row{}, "rank");
    return B;
}

// Enumerate the even-parity sign lines of this code. The first sign is +.
vector<Row> words(const Frame& B) {
    vector<Row> out;
    for (int k=0; k<(1<<17); ++k) {
        Row v{};
        v[0]=1;
        for (int i=1; i<18; ++i) v[i]=((k>>(i-1))&1) ? -1 : 1;
        bool full=true;
        for (int j=18; j<36; ++j) {
            int x=0;
            for (int i=0; i<18; ++i) x += v[i]*B[i][j];
            x=(x+36)%3;
            if (!x) { full=false; break; }
            v[j]=x==1 ? 1 : -1;
        }
        if (full && count(v.begin(),v.end(),-1)%2==0) out.push_back(v);
    }
    return out;
}

// Upper bound the size of any clique by covering P by independent sets.
bool possible(Mask P, int need, const vector<Mask>& adj) {
    if ((int)P.count()<need) return false;
    for (int i=1; i<need; ++i) {
        Mask pool=P;
        while (pool.any()) {
            auto k=pool._Find_first();
            P.reset(k);
            pool.reset(k);
            pool &= ~adj[k];
        }
        if (P.none()) return false;
    }
    return true;
}

// Pivot on a vertex p. A maximal clique either contains p or contains
// a non-neighbor of p. Only maximum-dimensional cliques are needed here.
void frames(const vector<Mask>& adj, Mask P, Mask chosen, vector<Mask>& result) {
    int need=36-(int)chosen.count();
    if (need==0) {
        result.push_back(chosen);
        return;
    }
    if (!possible(P, need, adj)) return;
    auto p=P._Find_first();
    Mask branch=P & ~adj[p];
    while (branch.any()) {
        auto j=branch._Find_first();
        branch.reset(j);
        P.reset(j);
        frames(adj, P & adj[j], chosen | Mask{}.set(j), result);
    }
}

// Test all disjoint packings, shortening the pool at each step.
bool packing(const vector<Mask>& graph, Mask pool, int left) {
    if (left==0) return true;
    while ((int)pool.count()>=left) {
        auto v=pool._Find_first();
        pool.reset(v);
        if (packing(graph,pool & graph[v],left-1)) return true;
    }
    return false;
}

int main() try {
    array<Frame,8> H;
    for (auto& A : H) {
        for (auto& v : A) {
            string s;
            require(bool(getline(cin,s)) && s.size()==36 &&
                    s.find_first_not_of("+-")==string::npos, "format");
            for (int j=0; j<36; ++j) v[j]=s[j]=='+' ? 1 : -1;
            require(count(v.begin(),v.end(),-1)%2==0, "parity");
        }
        for (int i=0; i<36; ++i) for (int j=0; j<i; ++j)
            require(dot(A[i],A[j])==0,"within");
    }
    require(cin.peek()==EOF,"extra data");
    for (int i=0; i<8; ++i) for (int j=0; j<i; ++j)
        for (const auto& u : H[i]) for (const auto& v : H[j]) {
            int x=dot(u,v);
            require(x==0 || abs(x)==12,"cross");
        }
    auto V=words(reduce(H[0]));
    require(V.size()==408, "line count");
    vector<Mask> adj(V.size());
    Mask all;
    for (size_t i=0; i<V.size(); ++i) {
        all.set(i);
        for (size_t j=0; j<V.size(); ++j) {
            int x=dot(V[i],V[j]);
            if (x==0) adj[i].set(j);
            else require(i==j || abs(x)==12, "line compatibility");
        }
    }
    vector<Mask> blocks;
    frames(adj, all, {}, blocks);
    require(blocks.size()==272,"basis count");
    for (size_t i=0; i<V.size(); ++i) {
        int n=0;
        for (const auto& B : blocks) if (B[i]) ++n;
        require(n==24,"bases through line");
    }
    vector<Mask> graph(blocks.size());
    Mask universe;
    for (size_t i=0; i<blocks.size(); ++i) {
        universe.set(i);
        for (size_t j=0; j<i; ++j) {
            require(blocks[i]!=blocks[j],"duplicate basis");
            if ((blocks[i]&blocks[j]).none()) {
                graph[i].set(j);
                graph[j].set(i);
            }
        }
    }
    require(!packing(graph,universe,9), "nine disjoint bases");
    cout << "PASS: rank 18, 408 even sign lines, 272 bases, no nine disjoint. "
            "Maximum with first matrix fixed is 8.\n";
} catch (const exception& e) {
    cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
