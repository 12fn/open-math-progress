// Separate Sturm check for just the seven triples used by proof.md section 8.
// A single weight-512 lift suffices, even at modulus 2048.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

struct Triple { int p,c,e; };
int main() {
    const Triple cases[]={{7,9,6},{11,93,10},{19,101,7},{23,89,11},
                           {31,33,6},{43,125,7},{47,305,11}};
    constexpr int k=512, bound=k*576/12, top=47*bound/12;
    vector<uint16_t> a(top+1,0);
    a[0]=1;
    // Ordered pairs of odd-part partitions. Reduction mod 65536
    // commutes with reducing the answer mod each requested 2^e.
    for (int col=0;col<2;++col)
        for (int s=1;s<=top;s+=2)
            for (int n=s;n<=top;++n) a[n]+=a[n-s];
    auto shifted=[&](int n)->int {
        assert(n>0 && n/12<=top);
        return n%12==1 ? a[n/12] : 0;
    };
    cout << "weight "<<k<<" bound "<<bound<<" top "<<top<<'\n';
    cout << "p c modulus p^511_residue PASS_columns omitted_indices(residue)\n";
    for (auto [p,c,e]:cases) {
        int mod=1<<e, pow=1;
        for(int i=1;i<k;++i) pow=pow*p%mod;
        assert((pow+c)%mod==0);
        for (int n=1;n<=bound;++n) {
            int entry=shifted(p*n);
            if (n%p==0) entry+=pow*shifted(n/p);
            if (entry%mod) {
                cerr << "Failed p="<<p<<" n="<<n<<'\n';
                return 1;
            }
        }
        cout <<p<<' '<<c<<' '<<mod<<' '<<pow<<' '<<bound;
        for (int u=(p*p-1)/12-p;u>=0;u-=p) {
            cout<<' '<<u<<'('<<a[u]%mod<<')';
            assert(a[u]%mod==0);
        }
        cout<<'\n';
    }
}
