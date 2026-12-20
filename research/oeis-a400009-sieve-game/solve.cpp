// Producer for 1 <= n <= 76. The core contains the 7-smooth labels.
// A large-prime column has places for cofactors 1..6 (six bits).
// A set of column types is a 64-bit word indexed by the six-bit mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using Word = uint64_t;
using Byte = uint8_t;
constexpr int N = 76;
constexpr Word bit(int i) { return Word(1) << i; }
constexpr Word star = bit(1);

struct Query {
    Word core = 0, columns = 0;
};

vector<int> smooth;
int factor[N+1], place[N+1];

void classify() {
    for (int i=2; i<=N; ++i) {
        int q=i;
        for (int p : {2,3,5,7})
            while (q%p==0) q/=p;
        if (q==1) {
            place[i] = smooth.size();
            smooth.push_back(i);
        } else {
            // q cannot have two prime factors >= 11.
            assert(q>=11 && i/q<=6);
            factor[i]=q;
            place[i]=i/q-1;
        }
    }
}

Query opening(int n, int move) {
    Query a;
    Word col[N+1]={};
    for (int i=2; i<=n; ++i) if (!move || i%move) {
        if (factor[i]) col[factor[i]] |= bit(place[i]);
        else a.core |= bit(place[i]);
    }
    for (Word b : col) if (b) a.columns ^= bit(b);
    return a;
}

unsigned upper[7]; // multiples in [1,6]
Word act(Word h, int d) {
    Word t=0;
    while (h) {
        unsigned b=countr_zero(h);
        h &= h-1;
        unsigned r = b & ~upper[d];
        if (r) t ^= bit(r);
    }
    return t;
}

struct Arc { unsigned index, parity; };
struct Column {
    vector<Arc> local;
    array<Arc,7> fromCore{};
};

map<Word,unsigned> ids;
vector<Column> cols;

// Insert dependencies first. Every strict reduction lowers the highest
// changed bit. A core action may also leave h unchanged.
Arc insertColumn(Word mask) {
    unsigned s = (mask & star) != 0;
    Word h = mask & ~star;
    auto it=ids.find(h);
    if (it!=ids.end()) return {it->second,s};
    Column row;
    for (Word types=h; types; types &= types-1) {
        unsigned b=countr_zero(types);
        for (unsigned moves=b; moves; moves &= moves-1) {
            unsigned r = b & ~upper[countr_zero(moves)+1];
            Word dest = h ^ bit(b) ^ (r ? bit(r) : 0);
            assert(dest<h);
            row.local.push_back(insertColumn(dest));
        }
    }
    for (int d=2; d<=6; ++d) {
        Word dest=act(h,d);
        if (dest!=h) {
            assert(dest<h);
            row.fromCore[d]=insertColumn(dest);
        }
    }
    unsigned j=cols.size();
    for (int d=2; d<=6; ++d)
        if (act(h,d)==h) row.fromCore[d]={j,0};
    cols.push_back(std::move(row));
    ids.emplace(h,j);
    return {j,s};
}

vector<Word> upset;
vector<Word> core;
void enumerate(Word chosen, Word candidates) {
    if (!candidates) {
        core.push_back(chosen);
        return;
    }
    int k=countr_zero(candidates);
    enumerate(chosen, candidates & ~upset[k]);
    enumerate(chosen | bit(k), candidates ^ bit(k));
}

int main() {
    classify();
    assert(smooth.size()<64);
    for (int d=1; d<=6; ++d)
        for (int j=d; j<=6; j+=d) upper[d] |= bit(j-1);

    vector<vector<Query>> requested(N+1);
    for (int n=1; n<=N; ++n) {
        requested[n].push_back(opening(n,0));
        for (int x=2; x<=n; ++x) requested[n].push_back(opening(n,x));
        for (auto a : requested[n]) insertColumn(a.columns);
    }
    for (int i : smooth) {
        Word up=0;
        for (int j : smooth) if (j%i==0) up |= bit(place[j]);
        upset.push_back(up);
    }
    enumerate(0,bit(smooth.size())-1);
    sort(core.begin(),core.end());
    unordered_map<Word,size_t> rank;
    rank.reserve(core.size());
    for (size_t i=0; i<core.size(); ++i) rank.emplace(core[i],i);
    assert(rank.size()==core.size());
    size_t width=cols.size();
    cerr << "core rows " << core.size() << ", column sets " << width
         << ", cells " << core.size()*width << endl;
    for (const auto& c : cols) assert(smooth.size()+c.local.size()<=62);
    vector<Byte> g(core.size()*width);
    for (size_t i=0; i<core.size(); ++i) {
        Byte *now=&g[i*width];
        const Byte *fixed[64], *changing[7]={};
        unsigned count=0;
        for (Word moves=core[i]; moves; moves &= moves-1) {
            int k=countr_zero(moves), d=smooth[k];
            size_t r=rank.at(core[i] & ~upset[k]);
            assert(r<i);
            if (d<=6) changing[d]=&g[r*width];
            else fixed[count++]=&g[r*width];
        }
        for (size_t j=0; j<width; ++j) {
            Word seen=0;
            for (unsigned k=0; k<count; ++k) seen |= bit(fixed[k][j]);
            for (int d=2; d<=6; ++d) if (changing[d]) {
                Arc a=cols[j].fromCore[d];
                seen |= bit(changing[d][a.index] ^ a.parity);
            }
            for (Arc a : cols[j].local)
                seen |= bit(now[a.index] ^ a.parity);
            now[j]=countr_one(seen);
        }
    }

    // Independent root lookup and a consistency check on the full options.
    for (int n=1; n<=N; ++n) {
        cout << n;
        int root=-1;
        bool seen[N+1]={};
        for (Query q : requested[n]) {
            auto v=g[rank.at(q.core)*width + ids.at(q.columns & ~star)]
                   ^ int((q.columns & star)!=0);
            cout << ' ' << v;
            if (root<0) root=v;
            else seen[v]=true;
        }
        cout << '\n';
        int m=0;
        while (seen[m]) ++m;
        assert(m==root);
    }
}
