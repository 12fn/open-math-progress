// Independent exhaustive verification of the minimum and multiplicities.
// g++ -std=c++20 -O3 check_lower.cpp -lcrypto -o check_lower
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>
#include <openssl/evp.h>
using namespace std;

using Word = uint32_t;
using Long = uint64_t;
using Bits = __uint128_t;
static_assert(endian::native == endian::little, "certificate uses little endian");
void require(bool ok, const string& msg) {
    if (!ok) throw runtime_error(msg);
}

struct Digest {
    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    Digest() { require(ctx && EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr), "SHA init"); }
    ~Digest() { EVP_MD_CTX_free(ctx); }
    void append(const void* p,size_t n) {
        require(EVP_DigestUpdate(ctx,p,n), "SHA update");
    }
    string finish() {
        unsigned char out[32];
        require(EVP_DigestFinal_ex(ctx,out,nullptr), "SHA final");
        ostringstream s;
        for (auto c:out) s<<hex<<setw(2)<<setfill('0')<<int(c);
        return s.str();
    }
};

// A cell at (x,y) is bit min(x,y) on line W-1+x-y.
// A profile contains four successive lines, earliest line least significant.
struct Site { int line, bit; };
struct Placement {
    array<Site,7> cells;
    Bits first4 = 0;
    Word last = 0;
};
struct Board {
    int W, w;
    vector<int> len;
    vector<vector<Placement>> starts;
    Board(int side,int width): W(side),w(width),len(2*W+10),starts(len.size()) {
        require(0<w && w<W && w<=30 && W>=4,"board bounds");
        for(int r=0;r<2*W-1;++r)
            len[r]=min({r+1,2*W-1-r,w});
        // Generate in Cartesian coordinates from a single template.
        const int base[7][2]={{0,0},{1,0},{2,0},{3,0},{4,0},{1,1},{2,1}};
        for (int a=0;a<W;++a) for (int b=0;b<W;++b) {
            if (a>=w && b>=w) continue;
            for (int k=0;k<8;++k) {
                Placement p;
                int lo=2*W, hi=-1;
                bool fits=true;
                for (int j=0;j<7;++j) {
                    int u=base[j][0], v=base[j][1];
                    if(k&1) swap(u,v);
                    int x=a+((k&2)?-u:u), y=b+((k&4)?-v:v);
                    if (x<0 || y<0 || x>=W || y>=W || (x>=w && y>=w)) {
                        fits=false;
                        break;
                    }
                    int r=W-1+x-y;
                    p.cells[j]={r,min(x,y)};
                    lo=min(lo,r); hi=max(hi,r);
                }
                if (!fits) continue;
                require(hi-lo==4,"unexpected span");
                for(auto [r,i]:p.cells) {
                    require(i<len[r],"bad position");
                    if(r==hi) p.last |= Word(1)<<i;
                    else p.first4 |= Bits(1)<<((r-lo)*32+i);
                }
                starts[lo].push_back(p);
            }
        }
    }
    Word full(int r) const { return (Word(1)<<len[r])-1; }
    Bits band(int r) const {
        Bits z=0;
        for (int i=0;i<4;++i) z |= Bits(full(r+i))<<(32*i);
        return z;
    }
};

// Exact open-addressed set. Probing always compares all 128 bits.
// The high bit of a 32-bit lane can never be occupied.
struct Profiles {
    static constexpr Bits unused=~Bits(0);
    vector<Bits> slots;
    size_t count=0;
    vector<Long> weights;
    Profiles(): slots(16,unused),weights(16,0) {}
    size_t locate(Bits a) const {
        Long z=Long(a)*0x9e3779b185ebca87ULL + Long(a>>64)*0xc2b2ae3d27d4eb4fULL;
        z=(z^(z>>29))*0x165667b19e3779f9ULL;
        size_t m=slots.size()-1, j=(z^(z>>32))&m;
        while (slots[j]!=unused && slots[j]!=a) j=(j+1)&m;
        return j;
    }
    void add(Bits a, Long weight=1) {
        size_t j=locate(a);
        require(weights[j]+weight>=weight, "addition overflow");
        weights[j]+=weight;
        if(slots[j]!=unused) return;
        slots[j]=a;
        if(++count * 10 >= slots.size()*7) {
            vector<Bits> old;
            slots.swap(old);
            slots.assign(2*old.size(),unused);
            vector<Long> prev;
            prev.swap(weights);
            weights.assign(slots.size(),0);
            for(size_t i=0;i<old.size();++i) if(old[i]!=unused) {
                size_t pos=locate(old[i]); slots[pos]=old[i]; weights[pos]=prev[i];
            }
        }
    }
};

// Necessary condition at either end of a cut. Project every eligible
// placement to a patch, dropping outside cells, then test exact cover.
struct Patch {
    static constexpr int width=10, depth=8;
    static constexpr Word strip=(1u<<width)-1;
    vector<Bits> choices[width*depth];
    int shift[depth];
    Bits beyond=0;
    vector<Long> memo;
    static int low(Bits n) {
        return Long(n) ? countr_zero(Long(n)) : 64+countr_zero(Long(n>>64));
    }
    Patch(const Board& b,int start,bool right,int logSize): memo(1<<logSize,~Long(0)) {
        for (int i=0;i<depth;++i) {
            shift[i]=right?max(0,b.len[start+i]-width):0;
            if(i>=4) beyond |= Bits((b.full(start+i)>>shift[i]) & strip)<<(i*width);
        }
        for (int i=0;i<depth;++i) for (auto& p:b.starts[start+i]) {
            Bits z=0;
            for(auto [r,j]:p.cells) {
                int t=r-start;
                if (t>=depth) continue;
                int x=j-shift[t];
                if (0<=x && x<width) z |= Bits(1)<<(t*width+x);
            }
            if(z) choices[low(z)].push_back(z);
        }
        for(auto& row:choices) {
            sort(row.begin(),row.end(),greater<Bits>());
            row.erase(unique(row.begin(),row.end()),row.end());
        }
    }
    bool cover(Bits cells) const {
        if (!cells) return true;
        for(Bits z:choices[low(cells)])
            if((cells&z)==z && cover(cells^z)) return true;
        return false;
    }
    bool accepts(Bits unfilled) {
        Long key=0;
        for (int i=0;i<4;++i)
            key |= Long((unfilled>>(32*i+shift[i]))&strip)<<(width*i);
        Long t=key*0xd1342543de82ef95ULL;
        Long& m=memo[(t^(t>>37))&(memo.size()-1)];
        if ((m>>1)!=key) m=key*2+cover(beyond|key);
        return m&1;
    }
};

Bits reverse_lines(Bits a) {
    return (a<<96) | (Bits(Word(a>>32))<<64) |
           (Bits(Word(a>>64))<<32) | (a>>96);
}

struct Transition {
    const Profiles& before;
    Profiles& after;
    vector<Placement> by_highest[32];
    Patch left,right;
    bool finalStep;
    Bits common;
    Long total=0,weight=0;
    Transition(const Board& b,int r,const Profiles& src,Profiles& dst,int lg):
        before(src),after(dst),left(b,r+1,false,lg),right(b,r+1,true,lg),
        finalStep(r==b.W-3), common(b.band(r)) {
        for(auto& p:b.starts[r])
            by_highest[bit_width(Word(p.first4))-1].push_back(p);
        for(size_t i=0;i<before.slots.size();++i) {
            if (before.slots[i]==Profiles::unused) continue;
            weight=before.weights[i];
            visit(before.slots[i],b.full(r+4));
        }
    }
    void visit(Bits blank,Word tail) {
        if(Word(blank)) {
            // All cells higher than the last blank on this line are taken.
            for(auto& p:by_highest[bit_width(Word(blank))-1]) {
                if ((blank&p.first4)==p.first4 && (tail&p.last)==p.last) {
                    visit(blank^p.first4,tail^p.last);
                }
            }
        } else {
            Bits holes=(blank>>32) | (Bits(tail)<<96);
            if(finalStep) {
                // The transpose must supply exactly these holes.
                Long other=before.weights[before.locate(reverse_lines(holes)^common)];
                require(other<=(~Long(0)-total)/weight, "sum overflow");
                total+=weight*other;
            } else if(left.accepts(holes) && right.accepts(holes)) after.add(holes,weight);
        }
    }
};

pair<Long,string> certify(int W,int w) {
    Long ways=0;
    Board b(W,w);
    Profiles current;
    current.add(b.band(0));
    Digest sha;
    ostringstream trace;
    for(int r=0;r<=W-3;++r) {
        Profiles dest;
        int lg=clamp(int(bit_width(current.count))+1,6,18);
        Transition t(b,r,current,dest,lg);
        ways=t.total;
        if(r==W-3) break;
        Long size=dest.count;
        sha.append(&size,sizeof size);
        sha.append(dest.slots.data(),dest.slots.size()*sizeof(Bits));
        sha.append(dest.weights.data(),dest.weights.size()*sizeof(Long));
        trace<<' '<<size;
        if(getenv("PROGRESS")) cerr<<W<<" "<<w<<" "<<r<<" "<<size<<endl;
        if(!size) break;
        current=move(dest);
    }
    return {ways, to_string(W)+" "+to_string(w)+" "+to_string(ways)+trace.str()+" "+sha.finish()};
}

int main(int argc,char** argv) try {
    if(argc==4 && string(argv[1])=="--case") {
        cout<<certify(stoi(argv[2]),stoi(argv[3])).second<<endl;
        return 0;
    }
    require(argc==2,"supply a transcript or --record");
    bool record=string(argv[1])=="--record";
    ifstream input;
    if(!record) { input.open(argv[1]); require(bool(input),"missing transcript"); }
    int smaller=0, equal=0;
    for(int W=2;2*W-1<=7*135;++W) for(int w=1;w<W;++w) {
        int area=W*W-(W-w)*(W-w);
        if(area%7 || area>7*135) continue;
        auto [ways,result]=certify(W,w);
        require(ways==((W==33 && w==21)?24:0),"wrong count on "+result);
        if(area==7*135) ++equal;
        else ++smaller;
        string line;
        if(record) cout<<result<<endl;
        else require(bool(getline(input,line)) && line==result,
                     "transcript mismatch at "+to_string(W)+","+to_string(w));
    }
    string extra;
    if(!record) require(!getline(input,extra) && input.eof(),"trailing data or read failure");
    require(smaller==320 && equal==8,"unexpected board totals");
    cerr<<"OK, "<<smaller<<" smaller candidates excluded, "<<equal
        <<" equality cases checked, 24 tilings on (33,21) only"<<endl;
    return 0;
} catch(const exception& e) {
    cerr<<e.what()<<endl;
    return 1;
}
