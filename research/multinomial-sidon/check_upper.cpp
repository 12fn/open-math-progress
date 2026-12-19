// Standalone checker for prefix upper bounds. Compile with C++17.
// No search inputs or libraries are needed.  Run as check_upper n U file.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Word = uint64_t;
static void require(bool b, const char *msg) {
    if (!b) throw runtime_error(msg);
}

// Build the denominator products by unbounded knapsack over part sizes.
vector<Word> universe(int n) {
    require(1 <= n && n <= 20, "order out of range");
    vector<set<Word>> den(n+1);
    den[0].insert(1);
    Word fact=1;
    for (int p=1; p<=n; ++p) {
        fact *= p;
        for (int t=p; t<=n; ++t)
            for (Word d : den[t-p]) den[t].insert(d*fact);
    }
    vector<Word> values;
    for (Word d : den[n]) {
        require(fact%d==0, "nonintegral coefficient");
        values.push_back(fact/d);
    }
    reverse(values.begin(),values.end());
    return values;
}

// Each pair of equal positive differences gives a forbidden support.
// Index it by its least vertex. Pack the other vertices relative to that
// vertex when possible and fall back to explicit tests for long spans.
struct Test {
    Word allow[8][256]{};
    vector<Word> close;
    struct Far {int a,b,c;};
    vector<Far> far;
};
struct Verifier {
    vector<Test> tests;
    vector<int> bound;
    vector<unsigned char> selected;
    explicit Verifier(const vector<Word> &v):tests(v.size()),selected(v.size()) {
        map<Word,vector<pair<int,int>>> seen;
        int N=v.size();
        for (int a=0;a<N;++a) {
            for (int b=a+1;b<N;++b) {
                auto &group=seen[v[b]-v[a]];
                for (auto [x,y] : group) {
                    // x < a, x < y, y < b. May have a=y.
                    if (b-x<=64) {
                        auto bit=[x](int i){return Word(1)<<(i-x-1);};
                        tests[x].close.push_back(bit(a)|bit(y)|bit(b));
                    } else {
                        // If a>y, the same support occurs for the equal
                        // differences v[a]-v[x] = v[b]-v[y].
                        if (a<=y) tests[x].far.push_back({a,y,b});
                    }
                }
                group.emplace_back(a,b);
            }
        }
        for (Test &t : tests) {
            sort(t.close.begin(),t.close.end());
            t.close.erase(unique(t.close.begin(),t.close.end()),t.close.end());
            // allow[p][q] bit j indicates that byte p equal to q
            // supplies all bits required there by short mask j.
            const int m=min<int>(t.close.size(),64);
            for (int j=0;j<m;++j)
                for (int p=0;p<8;++p) {
                    int need=(t.close[j]>>(8*p))&255;
                    for (int q=0;q<256;++q)
                        if ((q&need)==need) t.allow[p][q] |= Word(1)<<j;
                }
            t.close.erase(t.close.begin(),t.close.begin()+m);
        }
    }

    // chosen bit j means index end+j is in the set already constructed.
    // Try to prepend count more indices below end. On entry the earlier
    // bounds for all smaller cardinalities have already been proved.
    bool possible(int count, int end, Word chosen, int first) {
        for (int x=end-1; x>=first; --x,chosen<<=1) {
            const Test &t=tests[x];
            Word hit=~Word(0);
            for (int p=0;p<8;++p) hit&=t.allow[p][(chosen>>(8*p))&255];
            if (hit) goto next_x;
            for (Word mask : t.close)
                if ((mask & chosen)==mask) goto next_x;
            for (const auto &f : t.far)
                if (selected[f.a] & selected[f.b] & selected[f.c]) goto next_x;
            if (count==1) return true;
            selected[x]=1;
            if (possible(count-1,x,(chosen<<1)|1,bound[count-1]-1)) return true;
            selected[x]=0;
            next_x:;
        }
        return false;
    }
    // Prove that a k-element set needs at least 'length' positions.
    // The first k-1 require at least bound[k-1] positions.
    void step(int length) {
        int k=bound.size();
        if (possible(k,length-1,0,bound[k-1])) {
            cerr<<"failed at k="<<k<<" prefix="<<length-1<<"\n";
            throw runtime_error("prefix admits forbidden cardinality");
        }
        bound.push_back(length);
    }
    int check(int N, istream &file) {
        bound.push_back(0);
        for (int i=1;i<=N;i++) {
            int r;
            require(bool(file>>r),"missing or invalid entry");
            int prev=int(bound.size())-1;
            require(r==prev || r==prev+1,"bad prefix increment");
            if (r>prev) step(i);
        }
        int upper=int(bound.size())-1;
        step(N+1);
        return upper;
    }
};

#ifndef SIDON_CHECKER_LIBRARY
int main(int argc,char **argv) try {
    require(argc>=4,"usage: check_upper n U certificate [interior cut positions...]");
    int n=stoi(argv[1]);
    auto v=universe(n);
    ifstream cert(argv[3]);
    int start=0,sum=0;
    for (int i=4;i<=argc;++i) {
        int end=i==argc ? int(v.size()) : stoi(argv[i]);
        require(start<end && end<=int(v.size()), "bad block endpoints");
        vector<Word> block(v.begin()+start,v.begin()+end);
        sum+=Verifier(block).check(end-start,cert);
        start=end;
    }
    string extra;
    require(!(cert>>extra) && cert.eof(),"trailing data");
    require(string(argv[2])=="auto" || sum==stoi(argv[2]),"wrong final entry");
    cout<<"OK n="<<n<<" universe="<<v.size()<<" upper="<<sum<<endl;
} catch (const exception &e) {
    cerr<<"REJECT: "<<e.what()<<endl; return 1;
}
#endif
