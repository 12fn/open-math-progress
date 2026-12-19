// Second combinatorial count. No length decomposition, power series, or Hecke input.
// No external input used to form counts other than the requested argument bound.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

int main() {
    ifstream in("counts.txt");
    vector<int> query, first, second;
    int t, l, a;
    while(in >> t >> l >> a) {
        assert(t>=0 && t<=3000000 && (query.empty() || t>query.back()));
        query.push_back(t);
        first.push_back(l);
        second.push_back(a);
    }
    assert(in.eof() && !query.empty());
    int T=query.back(), N=2*T;
    // Count a pair of partitions into odd parts of total t. Use arbitrary
    // multiplicity for each odd part and track the two colors in succession.
    // Each count is needed only modulo 64, so wrapping mod 256 suffices.
    vector<uint8_t> pairs(T+1);
    pairs[0]=1;
    for (int c=0;c<2;++c)
        for (int j=1;j<=T;j+=2)
            for (int u=j;u<=T;++u) pairs[u]+=pairs[u-j];
    for (size_t i=0; i<query.size(); ++i)
        assert(pairs[query[i]]%64==second[i]);
    cout<<"Two odd-part colors agree for "<<query.size()<<" arguments."<<endl;
    ifstream file("../checks/large.bin",ios::binary);
    assert(T>=49152);
    for (int u=0;u<=49152;++u) assert(file.get()==pairs[u]%64);
    assert(file.peek()==EOF);
    cout<<"Agrees with all 49153 bytes of large.bin."<<endl;
    // Process allowed part sizes in increasing order. Initially all partitions
    // are empty. e[t] counts those consisting solely of evens of weight 2t.
    // mixed[u] counts partitions of weight u with at least one odd (possibly
    // no evens). Once an odd occurs a larger even is prohibited.
    vector<uint8_t> e(T+1), mixed(N+1);
    e[0]=1;
    for (int s=1;s<=T;++s) {
        int j=2*s-1;
        // Add at least one j, using either an all-even predecessor or a
        // predecessor already containing odds. Ascending for repetitions.
        // Separate additions from e first, then allow any further copies.
        for (int v=0; v<=(N-j)/2; ++v) mixed[j+2*v]+=e[v];
        for (int u=j; u<=N; ++u) mixed[u]+=mixed[u-j];
        // Add the next even, 2s, at most once and only after evens.
        for (int v=T; v>=s; --v) e[v]+=e[v-s];
    }
    for (size_t i=0;i<query.size();++i) {
        int u=query[i];
        assert((mixed[2*u]+e[u])%64==first[i]);
    }
    cout<<"Direct increasing-part count agrees for "<<query.size()<<" arguments up to "<<N<<"."<<endl;
}
