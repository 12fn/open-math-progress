// Independent checker. Start with only the identity and propagate backwards
// at unchanged length to saturation. All quantities are computed before
// comparing with the certificate. No external libraries or search headers.
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using Bits = std::uint64_t;
static_assert(sizeof(Bits)==8);

[[noreturn]] void fail(const std::string &why) {
    std::cerr << "REJECT: " << why << '\n';
    std::exit(1);
}

struct Closure {
    int n, stride;
    int fact[11];
    std::vector<Bits> reached, pending;
    Bits counts[11][11][11] = {};

    explicit Closure(int length): n(length), stride(n<6 ? 1 : 1<<(n-6)) {
        fact[0]=1;
        for (int i=1;i<=n;i++) fact[i]=i*fact[i-1];
        reached.resize(fact[n]*stride);
        pending.resize(reached.size());
    }

    // Pick the indicated unused magnitude at each position (one based letters).
    void decode(int rank, int a[]) const {
        int pool[10]={1,2,3,4,5,6,7,8,9,10};
        for (int left=n;left>0;--left) {
            int slot=rank/fact[left-1];
            rank%=fact[left-1];
            *a++=pool[slot];
            for (int j=slot;j<left-1;j++) pool[j]=pool[j+1];
        }
    }

    int encode(const int a[]) const {
        int rank=0;
        for (int i=0;i<n;i++) {
            int smaller=0;
            for (int j=i+1;j<n;j++) smaller+=a[j]<a[i];
            rank+=smaller*fact[n-1-i];
        }
        return rank;
    }

    // Undo a reversal which joined the adjacent letters at gap g.
    // The other cut t is allowed at either outer boundary.
    void expand(const int a[], const Bits fresh[]) {
        for (int g=1;g<n;g++) {
            int d=a[g]-a[g-1];
            if (d!=1 && d!=-1) continue;
            int pair=(1<<(a[g]-1)) | (1<<(a[g-1]-1));
            int required=d==1 ? 0 : pair;
            int signs[256]; // at most 2^(n-2) for this pair
            int size=0;
            for (int b=0;b<stride;b++) {
                Bits word=fresh[b];
                while (word) {
                    int s=b*64+__builtin_ctzll(word);
                    word &= word-1;
                    if ((s & pair)==required) signs[size++]=s;
                }
            }
            if (!size) continue;
            for (int t=0;t<=n;t++) {
                if (t==g) continue;
                int l=t<g?t:g, h=t>g?t:g;
                int mask=0, pre[10];
                for (int j=0;j<n;j++) {
                    pre[j]=a[j];
                    if (l<=j && j<h) {
                        pre[j]=a[l+h-1-j];
                        mask+=1<<(a[j]-1);
                    }
                }
                int base=encode(pre)*stride;
                for (int i=0;i<size;i++) {
                    int s=signs[i]^mask;
                    int at=base+(s>>6);
                    Bits bit=Bits{1}<<(s&63);
                    if (!(reached[at]&bit)) {
                        reached[at]|=bit;
                        pending[at]|=bit;
                    }
                }
            }
        }
    }

    void compute() {
        reached[0]=pending[0]=1;
        bool changed;
        do {
            changed=false;
            for (int r=0;r<fact[n];r++) {
                Bits *p=pending.data()+stride*r;
                Bits any=0;
                for (int b=0;b<stride;b++) any|=p[b];
                if (!any) continue;
                changed=true;
                Bits fresh[16];
                for (int b=0;b<stride;b++) {
                    fresh[b]=p[b];
                    p[b]=0; // expansion can feed back into this same row
                }
                int a[10];
                decode(r,a);
                expand(a,fresh);
            }
        } while (changed);
    }

    void verify(std::ifstream &cert, std::ifstream &binary, bool full) {
        for (int r=0;r<fact[n];r++) {
            int a[10];
            decode(r,a);
            if (encode(a)!=r) fail("rank round trip");
            int second=n>1 ? a[1] : 0;
            for (int b=0;b<stride;b++) {
                Bits x=reached[r*stride+b];
                if (full) {
                    int bytes=n<=3 ? 1 : (n<6 ? 1<<(n-3) : 8);
                    for (int j=0;j<bytes;j++)
                        if (binary.get()!=int((x>>(8*j))&255))
                            fail("truth byte at length "+std::to_string(n)+
                                 ", permutation rank "+std::to_string(r)+
                                 ", byte "+std::to_string(8*b+j));
                }
                while (x) {
                    int s=b*64+__builtin_ctzll(x);
                    if (s>=(1<<n)) fail("sign out of range");
                    int negatives=0;
                    while (s) { negatives+=s%2; s/=2; }
                    ++counts[a[0]][second][negatives];
                    x &= x-1;
                }
            }
        }
        auto token=[&](std::string expected) {
            std::string got;
            if (!(cert>>got) || got!=expected)
                fail("length "+std::to_string(n)+", expected "+expected+", read "+got);
        };
        Bits sum=0;
        for (int first=1;first<=n;first++) {
            for (int second=0;second<=n;second++) {
                if ((second==0)!=(n==1) || first==second) continue;
                token("P"); token(std::to_string(n));
                token(std::to_string(first)); token(std::to_string(second));
                for (int k=0;k<=n;k++) {
                    Bits v=counts[first][second][k];
                    token(std::to_string(v));
                    sum+=v;
                }
            }
        }
        token("T"); token(std::to_string(n)); token(std::to_string(sum));
        std::cout << "checked " << n << "  " << sum << " / " << (Bits(fact[n])<<n)
                  << (full ? "  (all bits)" : "") << std::endl;
    }
};

int main(int argc, char **argv) {
    if (argc!=2 && argc!=3) fail("usage: ./check counts.txt [truth.bin]");
    std::ifstream cert(argv[1]), binary;
    if (!cert) fail("cannot open counts");
    if (argc==3) {
        binary.open(argv[2],std::ios::binary);
        if (!binary) fail("cannot open truth table");
    }
    for (int n=1;n<=10;n++) {
        Closure c(n);
        c.compute();
        c.verify(cert,binary,argc==3);
    }
    std::string extra;
    if (cert>>extra || !cert.eof() || cert.bad()) fail("counts trailer or I/O error");
    if (argc==3 && (binary.get()!=-1 || !binary.eof() || binary.bad()))
        fail("truth trailer or I/O error");
    std::cout << "ACCEPT\n";
}
