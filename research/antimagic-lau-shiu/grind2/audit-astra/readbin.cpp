// Independent checker: use the first triangle as a palette and test every
// triangle by its unordered triple. Decode the supplied column-major stream.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
using Z = int64_t;
using Triple = array<Z,3>;
static void test(bool ok){ if(!ok){ fputs("failed stream test\n",stderr); exit(1); } }
int main(int argc,char **argv){
    test(argc==4);
    uint32_t hdr[3];
    test(fread(hdr,4,3,stdin)==3);
    for(int i=0;i<3;i++) test(hdr[i]==strtoul(argv[i+1],nullptr,10));
    auto [a,b,m]=hdr;
    size_t n=size_t(a)*b,q=n*(2*m+1);
    test(0<n && 0<m && q<=350000000);
    vector<unsigned char> used((q+7)/8);
    vector<uint32_t> block(n);
    vector<Z> sums(2*n), cols(a), half(a);
    for(unsigned k=0;k<=2*m;k++){
        test(fread(block.data(),4,n,stdin)==n);
        for(size_t i=0;i<n;i++){
            auto x=block[i]; test(x>0 && x<=q);
            auto j=(x-1)/8, mask=1u<<((x-1)%8);
            test(!(used[j]&mask));
            used[j]|=mask;
            if(k) sums[2*i+((k-1)%2)]+=x;
            else sums[2*i]=sums[2*i+1]=x;
        }
        if(k){
            for(size_t i=0;i<a;i++){
                Z u=0;
                for(size_t h=i*b; h<(i+1)*b; ++h) u+=block[h];
                if(k%2) half[i]=u;
                else if(k==2) cols[i]=half[i]+u;
                else test(half[i]+u==cols[i]);
            }
        }
    }
    test(getchar()==EOF && feof(stdin) && !ferror(stdin));
    Triple first;
    for(size_t i=0;i<n;i++){
        Triple c={sums[2*i],sums[2*i+1],cols[i/b]};
        sort(c.begin(),c.end());
        if(!i)first=c;
        test(first==c && c[0]<c[1] && c[1]<c[2]);
    }
    printf("%u %u %u   %zu   %lld %lld %lld\n",a,b,m,q,(long long)first[0],(long long)first[1],(long long)first[2]);
}
