// Interval DP. Write one byte per connected induced position, in
// increasing vertex-mask order, including the empty position.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Word = uint64_t;
int main(int argc, char **argv) {
    if (argc!=2) return 2;
    int target=atoi(argv[1]);
    unsigned n, pattern;
    if (target==12) n=25, pattern=22108159;
    else if (target==13) n=30, pattern=45086534u<<1;
    else if (target==14) n=33, pattern=358588206u<<1;
    else return 2;
    // t[i] counts the extra vertices attached strictly before i.
    vector<int> t(n+1);
    for(unsigned i=0;i<n;i++) t[i+1]=t[i]+int(Word(pattern)>>i&1);
    using Table=vector<unsigned char>;
    vector<vector<Table>> g(n+1,vector<Table>(n+1));
    vector<pair<Word,unsigned>> cert{{0,0}};
    for(int i=0;i<t[n];i++) cert.emplace_back(Word(1)<<(n+i),1);
    for (unsigned d=0;d<=n;d++) for(unsigned l=0;l+d<=n;l++) {
        unsigned r=l+d;
        auto &row=g[l][r];
        int b=t[r]-t[l];
        row.resize(1u<<b);
        if (d==0) continue;
        for(unsigned m=0;m<row.size();m++) {
            unsigned used=0;
            for(int j=0;j<b;j++)
                if(m>>j&1) used |= 1u<<row[m^(1u<<j)];
            unsigned teeth=m<<t[l];
            auto bare=[&](unsigned i) {return t[i]==t[i+1] || !(teeth>>t[i]&1);};
            auto see=[&](unsigned i,unsigned j) {
                unsigned mm=(teeth>>t[i]) & ((1u<<(t[j]-t[i]))-1);
                used |= 1u<<g[i][j][mm];
            };
            // Remove a whole end column (one or two vertices).
            see(l+1,r);
            see(l,r-1);
            if (d>=2 && bare(l) && bare(l+1)) see(l+2,r);
            if (d>=2 && bare(r-2) && bare(r-1)) see(l,r-2);
            unsigned v=countr_one(used);
            if (v>=32) return 3;
            row[m]=v;
            Word spine=((Word(1)<<d)-1)<<l;
            cert.emplace_back(spine | (Word(teeth)<<n),v);
        }
    }
    sort(cert.begin(),cert.end());
    cerr<<"positions "<<cert.size()<<"  G "<<cert.back().second<<'\n';
    if (cert.back().second!=unsigned(target)) return 4;
    for(auto [mask,value]:cert) if (putchar(value)==EOF) return 5;
    return fflush(stdout)!=0;
}
