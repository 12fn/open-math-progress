// Standalone replay. Compile this file alone. No producer headers or data.
// Two sets of labels: smooth part (primes 2,3,5), remainder (including 7).
// All deletions on both sets use the original labels. No isolated-star rule.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace replay {
constexpr int limit = 76;
using Set = std::bitset<limit+1>;
Set erase[limit+1], base, other;
std::vector<int> primes;
std::vector<int> shared;

void require(bool test) {
    if (!test) {
        std::cerr << "internal replay failure\n";
        std::abort();
    }
}

void prepare() {
    for (int x=2; x<=limit; x++) {
        bool prime = true;
        for (int f=2; f<x; f++) if (x%f==0) prime=false;
        if (prime && x>=7) {
            primes.push_back(x);
            int k=0;
            for (int y=x; y<=limit; y+=x) {
                require(!other[y]);  // disjoint even for the group containing 49
                other.set(y);
                ++k;
            }
            require(k<=10);
        }
        for (int y=x; y<=limit; y+=x) erase[x].set(y);
    }
    for (int x=2; x<=limit; x++) if (!other[x]) {
        base.set(x);
        if ((erase[x] & other).any()) shared.push_back(x);
    }
    require(shared.size()<=10 && primes.size()<=limit);
}

// Replace identical pairs by nothing. Repack survivors by descending
// binary cofactor code, so the longest ones get the smallest primes.
Set reduce(Set b) {
    unsigned code[limit];
    int used=0;
    for (int p : primes) {
        unsigned z=0;
        for (int y=(limit/p)*p; y>0; y-=p) z=2*z+b[y];
        if (z) code[used++]=z;
    }
    std::sort(code,code+used);
    Set result;
    size_t next=0;
    while (used) {
        unsigned z=code[--used];
        if (used && z==code[used-1]) {
            --used;
            continue;
        }
        int p=primes.at(next++);
        for (int y=p; z; y+=p,z/=2) {
            require(y<=limit);
            if (z%2) result.set(y);
        }
    }
    require((result & ~other).none() && result.count()<=b.count());
    return result;
}

// DFS on literal subsets starting at the full base.
std::unordered_map<Set,int> baseId;
struct Step { int label, dest; };
std::vector<std::vector<Step>> lower;
int addBase(Set b) {
    auto found=baseId.find(b);
    if (found!=baseId.end()) return found->second;
    std::vector<Step> steps;
    for (int x=2; x<=limit; x++) if (b[x])
        steps.push_back({x,addBase(b & ~erase[x])});
    int index=lower.size();
    lower.push_back(std::move(steps));
    baseId[b]=index;
    return index;
}

// DFS of normalized remainders. Close under deletion by shared labels,
// even when a particular base disallows the move.
std::unordered_map<Set,int> otherId;
struct Row {
    std::vector<int> options;
    std::array<int,10> cross{};
};
std::vector<Row> rows;
int addOther(Set b) {
    auto found=otherId.find(b);
    if (found!=otherId.end()) return found->second;
    Row row;
    for (int y=2; y<=limit; y++) if (b[y]) {
        Set t=reduce(b & ~erase[y]);
        require(t.count()<b.count());
        row.options.push_back(addOther(t));
    }
    for (size_t i=0; i<shared.size(); i++) {
        Set t=b & ~erase[shared[i]];
        row.cross[i]=(t==b ? -1 : addOther(reduce(t)));
    }
    int index=rows.size();
    rows.push_back(std::move(row));
    otherId[b]=index;
    return index;
}

Set initial(int n) {
    Set b;
    for (int x=2; x<=n; x++) b.set(x);
    return b;
}

using Value = unsigned char;
std::vector<std::vector<Value>> table;
void compute() {
    addBase(base);
    // Include the genuine first children before doing any cancellation.
    for (int n=1; n<=limit; n++) {
        Set b=initial(n) & other;
        addOther(reduce(b));
        for (int x=2; x<=n; x++) addOther(reduce(b & ~erase[x]));
    }
    const int width=lower.size();
    std::cerr << rows.size() << " remainders by " << width << " bases\n";
    table.reserve(rows.size());
    for (const Row& r : rows) {
        table.emplace_back(width);
        Value *here=table.back().data();
        const Value *dest[limit+1];
        std::fill_n(dest,limit+1,here);
        for (size_t i=0; i<shared.size(); i++)
            if (r.cross[i]>=0) dest[shared[i]]=table.at(r.cross[i]).data();
        // Build a bitmap for options played in the remainder. Two halves
        // handle all possible values, even if an option value exceeds 63.
        using Bits = unsigned long long;
        std::vector<Bits> lo(width), hi(width);
        for (int k : r.options) {
            const Value *src=table.at(k).data();
            for (int j=0; j<width; j++) {
                int v=src[j];
                if (v<64) lo[j] |= 1ULL<<v;
                else hi[j] |= 1ULL<<(v-64);
            }
        }
        for (int j=0; j<width; j++) {
            Bits a=lo[j], b=hi[j];
            for (Step s : lower[j]) {
                int v=dest[s.label][s.dest];
                if (v<64) a |= 1ULL<<v;
                else b |= 1ULL<<(v-64);
            }
            int m=0;
            while (m<limit && (m<64 ? ((a>>m)&1) : ((b>>(m-64))&1))) ++m;
            require(m<limit);
            here[j]=m;
        }
    }
}

int value(Set b) {
    return table.at(otherId.at(reduce(b & other))).at(baseId.at(b & base));
}

// Construct the unique accepted byte string. In particular, there can
// be no unchecked extra records, repeated indices, or missing moves.
std::vector<std::string> expected() {
    std::vector<std::string> text;
    for (int n=1; n<=limit; n++) {
        Set b=initial(n);
        int g=value(b);
        std::ostringstream line;
        line << n << ' ' << g;
        bool reached[limit+1]={};
        for (int x=2; x<=n; x++) {
            int v=value(b & ~erase[x]);
            reached[v]=true;
            line << ' ' << v;
        }
        for (int i=0; i<g; i++) require(reached[i]);
        require(!reached[g]);
        text.push_back(line.str());
    }
    return text;
}

bool check(const char *name, const std::vector<std::string>& ref) {
    std::ifstream in(name,std::ios::binary);
    int lineNo=0;
    for (const auto& row : ref) {
        ++lineNo;
        std::string line;
        if (!std::getline(in,line) || in.eof() || line!=row) {
            std::cout << "REJECT " << name << " row " << lineNo << '\n';
            return false;
        }
    }
    if (in.peek()!=std::char_traits<char>::eof() || in.bad()) {
        std::cout << "REJECT " << name << " suffix\n";
        return false;
    }
    std::cout << "ACCEPT " << name << '\n';
    return true;
}
}

int main(int argc, char **argv) {
    if (argc<2) {
        std::cerr << "usage: ./check openings.txt [additional files...]\n";
        return 2;
    }
    replay::prepare();
    replay::compute();
    const auto ref=replay::expected();
    bool ok=true;
    for (int i=1; i<argc; i++) if (!replay::check(argv[i],ref)) ok=false;
    return ok ? 0 : 1;
}
