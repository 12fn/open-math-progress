// Additional audit of the verifier's actual filters. This uses the checker
// as the subject of the test and no source or inputs from discovery.
#define SIDON_CHECKER_LIBRARY
#include "check_upper.cpp"
#include <array>
using Tuple = array<int,4>;   // outer indices x,z and inner a,y as x,a,y,z

// Derive every forbidden pattern directly from distinct unordered pairs.
static set<Tuple> by_sums(const vector<Word>& v) {
    map<Word,vector<pair<int,int>>> sums;
    set<Tuple> result;
    for (int i=0;i<int(v.size());++i) {
        for (int j=i;j<int(v.size());++j) {
            auto& pairs=sums[v[i]+v[j]];
            for (auto [p,q] : pairs) {
                require(p<i && j<q,"bad orientation");
                result.insert({p,i,j,q});
            }
            pairs.emplace_back(i,j);
        }
    }
    return result;
}

// Decode each column as a conjunction. In a given byte the intersection
// of the accepted byte values is the uniquely required set of bits.
// Check its entire truth table before using the reconstructed mask.
static set<Tuple> decoded(const vector<Test>& filters) {
    set<Tuple> result;
    const int n=filters.size();
    for (int x=0;x<n;++x) {
        auto emit = [&](Word mask) {
            vector<int> ids;
            for (int j=0;j<64;++j)
                if ((mask>>j)&1) ids.push_back(x+1+j);
            require(ids.size()==2 || ids.size()==3,"wrong mask arity");
            require(ids.back()<n,"mask index outside table");
            result.insert({x,ids.front(),ids[ids.size()-2],ids.back()});
        };
        const Test& t=filters[x];
        for (int j=0;j<64;++j) {
            const Word bit=Word(1)<<j;
            const bool active=t.allow[0][255]&bit;
            Word mask=0;
            for (int p=0;p<8;++p) {
                int need=255;
                for (int q=0;q<256;++q)
                    if (t.allow[p][q]&bit) need&=q;
                for (int q=0;q<256;++q) {
                    bool accept=t.allow[p][q]&bit;
                    require(accept==(active && (q&need)==need),"bad byte truth table");
                }
                mask|=Word(need)<<(8*p);
            }
            if (active) emit(mask);
        }
        for (Word mask:t.close) emit(mask);
        for (auto r:t.far) result.insert({x,r.a,r.b,r.c});
    }
    return result;
}

int main(int argc,char **argv) try {
    require(argc==1 || (argc==2 && string(argv[1])=="--mutate"),"usage: check_tables [--mutate]");
    for (int n=17;n<=20;++n) {
        const auto v=universe(n);
        auto tables=Verifier(v).tests;
        if (argc==2) {
            // Choose a live filter. No conjunction can accept any value
            // of a byte while rejecting that byte with all bits set.
            for (auto &t:tables) if (t.allow[0][255]) {
                t.allow[1][255]=0;
                break;
            }
        }
        require(decoded(tables)==by_sums(v),"filters differ from sum collisions");
        cout<<"OK n="<<n<<" filters agree with sums\n";
    }
} catch (const exception &e) {
    cerr<<"REJECT: "<<e.what()<<endl; return 1;
}
