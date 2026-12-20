// Direct evaluation of a whole row, in two phases: all horizontal
// edges, then all vertical edges. No enumeration of the state space
// or assumption on which partitions can be reached.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>

using Weight = unsigned __int128;
using Key = std::uint64_t;
using Vector = std::unordered_map<Key, Weight>;
constexpr int W = 14;
constexpr Weight R = 930550;
constexpr Weight power(Weight x, int n) {return n ? x*power(x,n-1) : 1;}
static_assert(R*power(33,13) < power(95,13));
static_assert(95 < 33*3);

void require(bool ok, const char *why) {
    if (!ok) {std::cerr << "REJECT: " << why << '\n'; std::exit(1);}
}
void add(Vector& v, Key k, Weight a) {
    auto& z = v[k];
    require(z <= ~Weight(0) - a,"addition would overflow");
    z += a;
}
// Nibble i names the least site in the block of i.
int rep(Key s, int i) {return int((s >> (4*i)) & 15);}
Key setrep(Key s, int i, int r) {
    return s ^ (Key(rep(s,i)^r) << (4*i));
}
Key unite(Key s, int a, int b) {
    if (a > b) std::swap(a,b);
    for (int i=b; i<W; i++) if (rep(s,i)==b) s=setrep(s,i,a);
    return s;
}
// Replace site i by a fresh singleton, or kill the branch when this
// would strand a connected component. Zero is never a detached state.
Key detach(Key s, int i) {
    int a=rep(s,i);
    if (a != i) return setrep(s,i,i);
    int next=-1;
    for (int j=i+1; j<W; ++j) if (rep(s,j)==i) {
        if (next<0) next=j;
        s=setrep(s,j,next);
    }
    return next<0 ? 0 : s;
}
Vector read_witness() {
    Vector v;
    std::string line;
    while (std::getline(std::cin,line)) {
        require(line.size()>=W+2 && line.size()<=W+1+26 && line[W]==' ',"line format");
        int first[W]={}, used=0;
        Key s=0;
        for (int i=0; i<W; ++i) {
            int id=line[i]-'a';
            require(0<=id && id<=used && id<W, "partition format");
            if (id==used) first[used++]=i;
            s=setrep(s,i,first[id]);
            require(i==0 || rep(s,i)!=rep(s,i-1),"pending loop");
        }
        Weight a=0;
        for (std::size_t j=W+1;j<line.size();++j) {
            int d=line[j]-'0';
            require(0<=d && d<=9,"invalid weight");
            a=a*10+d;
        }
        require(a>0 && a<=power(10,25),"weight out of range");
        require(v.emplace(s,a).second,"duplicate state");
    }
    require(std::cin.eof() && !std::cin.bad(),"read error");
    Key initial=0;
    for (int i=0;i<W;++i) initial=setrep(initial,i,i);
    require(v.count(initial),"missing initial state");
    return v;
}
int main() {
    const Vector witness=read_witness();
    require(witness.size()==41835,"witness size");
    Vector a=witness, b;
    for (int i=0;i<W-1;++i) {
        b.clear();
        for (const auto& [s,f]: a) {
            int j=rep(s,i), k=rep(s,i+1);
            if (j==k) continue; // loop: neither delete nor contract
            add(b,s,f);
            add(b,unite(s,j,k),f);
        }
        a.swap(b);
    }
    for (int i=W-1;i>=0;--i) {
        b.clear();
        for (const auto& [s,f]: a) {
            // Contracting the vertical edge leaves the partition intact.
            // A horizontal loop in the new row can already be rejected.
            if (i==W-1 || rep(s,i)!=rep(s,i+1)) add(b,s,f);
            Key z=detach(s,i);
            if (z!=0) add(b,z,f);
        }
        a.swap(b);
    }
    for (const auto& [s,f]: a) {
        auto it=witness.find(s);
        require(it!=witness.end(),"support escapes");
        require(f<R*it->second, "failed comparison");
    }
    std::cout << "PASS width 14, " << witness.size()
              << " positive coordinates, T v <= " << unsigned(R) << " v\n";
}
