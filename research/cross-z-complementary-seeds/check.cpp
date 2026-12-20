// Independent certificate verifier. No dependency on the generator.
// A set bit denotes a minus sign, positions counted from bit zero.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using W = __uint128_t;
using std::string;
using std::vector;

static U low(int d) { return (U(1)<<d)-1; }
static U flip(U x,int d) { // low d bits, in reverse order
    x=__builtin_bswap64(x);
    for (auto [s,m] : {std::pair{4,0x0f0f0f0f0f0f0f0fULL},
                      {2,0x3333333333333333ULL},{1,0x5555555555555555ULL}})
        x=((x&m)<<s)|((x>>s)&m);
    return x>>(64-d);
}
static int mismatch(U x,int d,U refl) {
    return std::popcount((x^flip(x^refl,d)) & low(d));
}
static W complete(U x,int len,U refl) {
    int d=len/2;
    return W(x) | (W(flip(x^refl,d))<<(len-d));
}
static int differences(W x,int len,int k) {
    W z=(x^(x>>k)) & ((W(1)<<(len-k))-1);
    return std::popcount(U(z))+std::popcount(U(z>>64));
}
static string decode(W w,int len) {
    string s;
    for(int i=0;i<len;i++) s += ((w>>i)&1) ? '-' : '+';
    return s;
}
// Test actual concatenations by Definition 3 with both signs of the lag.
static void direct(string a,string b) {
    int N=a.size()+b.size(), Z=N/2-1;
    vector<int> c,d;
    for(char q:a+b) {
        int v=q=='+' ? 1 : -1;
        d.push_back(c.size()<a.size()?v:-v);
        c.push_back(v);
    }
    for(int k=1-N;k<N;k++) {
        int C=0,D=0;
        for(int i=0;i<N;i++) {
            int j=i+k;
            if(j<0 || j>=N) continue;
            C+=c[i]*c[j]+d[i]*d[j];
            D+=c[i]*d[j]+d[i]*c[j];
        }
        if((k==0 ? C!=2*N : abs(k)==N/2 ? abs(C)!=2 : C!=0)
           || (abs(k)>=N-Z && D!=0)) throw std::runtime_error("direct test failed");
    }
}
struct Verify {
    int n,delta;
    U ar,br;
    U level[100]{};
    vector<string> found;
    // Before t, have already assigned the low da, db bits.
    void grow(U a,U b,int da,int db,int t) {
        if(2*t<=n && n>4) {
            // The opposite end of each overlap is dictated by reflection.
            int p=t-1, q=t+1;
            int score[4];
            for(U i=0;i<(U(1)<<(p-da));i++)
                score[i]=mismatch(a|(i<<da),p,ar);
            for(U j=0;j<(U(1)<<(q-db));j++) {
                U y=b|(j<<db);
                int need=t-mismatch(y,q,br);
                for(U i=0;i<(U(1)<<(p-da));i++) if(score[i]==need) {
                    ++level[t];
                    grow(a|(i<<da),y,p,q,t+delta);
                }
            }
            return;
        }
        // Now complete both rows, with one choice per remaining free bit.
        int ha=n/2, hb=n/2+1;
        for(U i=0;i<(U(1)<<(ha-da));i++) {
            W A=complete(a|(i<<da),n-1,ar);
            for(U j=0;j<(U(1)<<(hb-db));j++) {
                W B=complete(b|(j<<db),n+1,br);
                int z=t;
                for(;z<n;z+=delta) {
                    if(differences(A,n-1,n-z)+differences(B,n+1,n-z)!=z) break;
                    ++level[z];
                }
                if(z==n) {
                    string s=decode(A,n-1), v=decode(B,n+1);
                    direct(s,v);
                    found.push_back(s+" "+v);
                }
            }
        }
    }
    string run(int M) {
        n=M/2;
        delta=n%2?1:2;
        std::ostringstream cert;
        cert<<"M "<<M<<"\n";
        for(int e:{-1,1}) {
            U signmask=(e==1 ? 0 : ~U(0));
            if(n%2) {
                ar=signmask;
                br=signmask^~U(1); // only index zero keeps the endpoint sign
            } else {
                br=signmask^0xaaaaaaaaaaaaaaaaULL;
                ar=~br;
                if((br>>(n/2))&1) continue;
            }
            std::fill_n(level,100,0);
            grow(0,0,1,2,2);
            cert<<"tree "<<e<<" 1";
            for(int i=2;i<n;i+=delta) cert<<" "<<level[i];
            cert<<"\n";
        }
        std::sort(found.begin(),found.end());
        cert<<"solutions "<<found.size()<<"\n";
        for(const string& s:found) cert<<s<<"\n";
        return cert.str();
    }
};
int main(int argc,char **argv) {
    if(argc<3) { std::cerr<<"Usage: check FILE M...\n"; return 2; }
    std::ifstream f(argv[1],std::ios::binary);
    if(!f) return 2;
    for(int k=2;k<argc;k++) {
        int M=std::stoi(argv[k]);
        if(M<6 || M>180 || M%2) return 2;
        string expected=Verify{}.run(M);
        string got(expected.size(),' ');
        if(!f.read(got.data(),got.size()) || got!=expected) {
            std::cerr<<"REJECT at M="<<M<<"\n"; return 1;
        }
        std::cout<<"OK M="<<M<<std::endl;
    }
    if(f.peek()!=EOF || f.bad()) { std::cerr<<"REJECT trailing bytes or read error\n"; return 1; }
}
