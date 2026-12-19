// Independent test of (1.2). Signed Euler factors, Newton inversion, plain
// powers and products. No theta identities, extraction, or fifth-power tricks.
// g++ -O3 -march=native -fopenmp -std=c++17 large.cpp -o large
// OMP_NUM_THREADS=4 ./large 28 24   (after counts.py)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
using u=uint32_t;
using big=uint64_t;
using Vec=vector<u>;
using Poly=vector<int8_t>;  // balanced representatives -2..2
static void check(bool b,const char* why){ if(!b) throw runtime_error(why); }
constexpr u P=2013265921, generator=31, minusinv=P-2;  // P = 15*2^27+1
constexpr big R=big(1)<<32;
static_assert(u(P*minusinv)==u(-1));
u powm(u x,u k){
    u z=1;
    while(k){if(k&1) z=big(z)*x%P; x=big(x)*x%P; k>>=1;}
    return z;
}
inline u red(u a){return a>=P?a-P:a;}
inline u plusp(u a,u b){return red(a+b);}
inline u minusp(u a,u b){return red(a+P-b);}
inline u mont(u a,u b){ // a*b / 2^32 (mod P)
    big v=big(a)*b;
    u m=u(v)*minusinv;
    return red(u((v+big(m)*P)>>32));
}
inline int balanced(int a){return (a%5+7)%5-2;}
Vec w;
int block;
void init(int logblock){
    for(u j=2;big(j)*j<=P;j++) check(P%j!=0,"prime");
    block=1<<logblock;
    w.resize(2*block);
    w[1]=R%P;
    for(int h=2; h<2*block; h*=2){
        const u root=powm(generator,(P-1)/(2*h));
        check(powm(root,h)==P-1,"root order");
        const u r=root*R%P;
        #pragma omp parallel for if(h>=65536)
        for(int j=0;j<h/2;j++){
            w[h+2*j]=w[h/2+j];
            w[h+2*j+1]=mont(w[h/2+j],r);
        }
    }
}

// Split in frequency on the way down, merge in time on the way up.
// Using the same roots in both directions produces a reversed output.
template<bool up>
inline void group(u* a,int h,int lo,int hi){
    #pragma omp simd
    for(int j=lo;j<hi;j++){
        u x=a[j], y=a[h+j], z=w[h+j];
        if(up){
            y=mont(y,z); a[j]=plusp(x,y); a[h+j]=minusp(x,y);
        }else{
            a[j]=plusp(x,y); a[h+j]=mont(minusp(x,y),z);
        }
    }
}
template<bool up>
void ntt(Vec& a){
    const int n=a.size(), tile=min(4096,n);
    #pragma omp parallel if(n>=65536)
    {
        if(!up){
            for(int h=n/2;h>=tile;h/=2){
                #pragma omp for schedule(static)
                for(int j=0;j<n/2;j+=tile){
                    int k=j&(h-1);
                    group<false>(a.data()+2*(j-k),h,k,k+tile);
                }
            }
        }
        #pragma omp for schedule(static)
        for(int base=0;base<n;base+=tile){
            for(int h=(up?1:tile/2); h>=1 && h<tile; h=(up?2*h:h/2)){
                for(int i=base;i<base+tile;i+=2*h) group<up>(a.data()+i,h,0,h);
            }
        }
        if(up){
            for(int h=tile;h<n;h*=2){
                #pragma omp for schedule(static)
                for(int j=0;j<n/2;j+=tile){
                    int k=j&(h-1);
                    group<true>(a.data()+2*(j-k),h,k,k+tile);
                }
            }
        }
    }
}
Vec forward(const Poly& a,int start,int b){
    Vec x(2*b);
    const int n=min(b,int(a.size())-start);
    #pragma omp parallel for if(n>=65536)
    for(int i=0;i<n;i++){
        int v=a[start+i];
        x[i]=v<0 ? u(v+int(P)) : u(v);
    }
    ntt<false>(x);
    return x;
}

int multiplications=0;
Poly mul(const Poly& a,const Poly& b,int n){
    check(n>0 && (n&(n-1))==0,"precision");
    ++multiplications;
    const int L=min(n,block), N=2*L, nb=n/L;
    const bool square=&a==&b;
    const int na=min(nb,(int(a.size())+L-1)/L);
    const int nc=min(nb,(int(b.size())+L-1)/L);
    vector<Vec> A(na),B(square?0:nc);
    for(int i=0;i<na;i++) A[i]=forward(a,i*L,L);
    if(!square) for(int i=0;i<nc;i++) B[i]=forward(b,i*L,L);
    auto& C=square?A:B;
    // Pointwise Montgomery product contributes one R^-1. After the second
    // transform we undo that factor and the transform length together.
    const u scale=((R%P)*(R%P)%P)*powm(N,P-2)%P;
    Poly out(n);
    Vec x(N);
    for(int d=0;d<nb;d++){
        // A diagonal is the sum of the products of blocks with indices
        // adding to d. Split it if needed so even the largest signed
        // convolution lift is unique. Each summand has abs <= 4*L.
        const int limit=(P-1)/(8*L);
        check(limit>0,"batch size");
        for(int first=max(0,d-nc+1);first<=d && first<na;first+=limit){
            const int last=min({d+1,na,first+limit});
            fill(x.begin(),x.end(),0);
            for(int i=first;i<last;i++){
                const auto& y=A[i];
                const auto& z=C[d-i];
                #pragma omp parallel for simd if(N>=65536)
                for(int j=0;j<N;j++) x[j]=plusp(x[j],mont(y[j],z[j]));
            }
            ntt<true>(x);
            int impossible=0;
            const int span=min(N,n-d*L);
            #pragma omp parallel for reduction(+:impossible) if(N>=65536)
            for(int j=0;j<span;j++){
                u res=mont(x[(-j)&(N-1)],scale);
                int v=int(res)-(res>P/2?int(P):0);
                // Each ordinary integer product contributes at most 4 in abs.
                impossible+=(abs(v)>4*L*(last-first));
                out[d*L+j]=balanced(v+out[d*L+j]);
            }
            check(!impossible,"convolution bound");
        }
    }
    // Independent samples by the elementary product formula at both ends,
    // and off the block boundary. Also check every coefficient for n<=128.
    auto test=[&](int i){
        int64_t q=0;
        for(int j=max(0,i+1-int(b.size()));j<=i && j<int(a.size());j++) q+=a[j]*b[i-j];
        if(balanced(q%5)!=out[i]){cerr<<n<<" "<<i<<" "<<q<<" "<<int(out[i])<<endl; throw runtime_error("direct product");}
    };
    if(n<=128) for(int i=0;i<n;i++) test(i);
    else{ test(0); test(n/3); test(n-1); }
    return out;
}
Poly sq(const Poly& a){return mul(a,a,a.size());}
Poly operator*(const Poly& a,const Poly& b){
    check(a.size()==b.size(),"precision mismatch");
    return mul(a,b,a.size());
}
Poly subst(const Poly& a,int d,int n){
    check(big(a.size())*d>=big(n),"substitution precision");
    Poly b(n);
    for(int j=0;j*d<n;j++) b[j*d]=a[j];
    return b;
}
Poly euler(int n){
    // Euler pentagonal theorem, DLMF 27.14.4-5.
    Poly f(n);
    f[0]=1;
    for(int j=1;j*(3*j-1)/2<n;j++){
        for(int e:{j*(3*j-1)/2,j*(3*j+1)/2}) if(e<n) f[e]=(j%2?-1:1);
    }
    return f;
}
Poly invert(const Poly& f){
    int n=f.size();
    check(f[0]==1,"unit");
    Poly p(1,1);
    for(int m=2;m<=n;m*=2){
        Poly err=mul(f,p,m);
        for(auto& x:err) x=-x;
        err[0]+=2;
        p=mul(p,err,m);
    }
    Poly id=f*p;
    check(id[0]==1 && count(id.begin(),id.end(),0)==n-1,"inverse");
    return p;
}
struct Row{int r,s,k,o,extra;};
constexpr Row rows[]={{5,2,2,10,15},{4,4,5,10,15},{1,2,2,10,15},
    {3,1,6,10,15},{4,1,5,10,15},{5,3,2,20,5},{4,5,5,20,5},
    {1,3,2,20,5},{4,1,9,20,5}};
double start;
void mark(const char* s){cout<<s<<" products="<<multiplications<<" sec="<<omp_get_wtime()-start<<endl;}
int main(int argc,char** argv){
    start=omp_get_wtime();
    int power=(argc>1?stoi(argv[1]):28);
    int lb=(argc>2?stoi(argv[2]):24);
    check(13<=power && power<=28 && 8<=lb && lb<=26,"arguments");
    omp_set_num_threads(min(4,omp_get_max_threads()));
    int n=1<<power;
    init(min(power,lb));
    cout<<"degrees 0.."<<n-1<<" block="<<block<<" threads="<<omp_get_max_threads()<<endl;
    // H=f2^3/(f1^2*f4) handles odd sizes; T=f4/f2^2 handles even.
    // All powers use ordinary multiplication, including multiples of five.
    Poly H,T;
    {
        Poly f=euler(n), p=invert(f);
        mark("inverse checked");
        Poly o=sq(p)*subst(f,2,n);             // f2/f1^2
        T=Poly(o.begin(),o.begin()+n/2);      // T(q^2) below
        H=o*subst(sq(Poly(f.begin(),f.begin()+n/2))*subst(p,2,n/2),2,n);
        check(H*subst(T,2,n)==o,"parity split");
    }
    mark("parity split checked");
    array<Poly,37> odd,even;
    odd[1]=move(H); even[1]=move(T);
    auto extend=[](auto& p,int x,int y){p[x+y]=p[x]*p[y];};
    extend(odd,1,1); extend(odd,2,2); extend(odd,4,1); extend(odd,4,2);
    extend(odd,4,5); extend(odd,5,5); extend(odd,10,10); extend(odd,20,5);
    for(int x:{1,2,10}) Poly().swap(odd[x]);
    mark("odd powers");
    extend(even,1,1); extend(even,2,2); extend(even,4,4); extend(even,8,2);
    extend(even,8,10); extend(even,10,10); extend(even,18,18);
    for(int x:{1,4,8}) Poly().swap(even[x]);
    mark("even powers");
    ifstream pref("prefix.txt");
    int64_t tests=0,failures=0;
    for(auto [r,s,k,x,y]:rows){
        Poly b=odd[s*k]*subst(even[r*k],2,n);
        int rr,ss,kk;
        string digits;
        check(bool(pref>>rr>>ss>>kk>>digits) && rr==r && ss==s && kk==k &&
              digits.size()==5001,"prefix file");
        for(int i=0;i<int(digits.size());i++)
            check((b[i]+5)%5==digits[i]-'0',"integer crosscheck");
        int hist[5]={}, nz[25]={}, half[5]={};
        for(int i=0;i<n/2;i++) half[(b[i]+5)%5]++;
        cout<<"first half histogram";
        for(int t:half) cout<<" "<<t;
        cout<<endl;
        for(int i=0;i<n;i++){
            int v=(b[i]+5)%5;
            hist[v]++; nz[i%25]+=(v!=0);
        }
        cout<<"("<<r<<","<<s<<","<<k<<") prefix=5001 OK histogram";
        for(int t:hist) cout<<" "<<t;
        cout<<" nonzeros_by_class";
        for(int t:nz) cout<<" "<<t;
        cout<<endl;
        for(int off:{x,y}){
            int checks=(n-1-off)/25+1;
            cout<<"  offset="<<off<<" checks="<<checks<<" last_degree="<<off+25*(checks-1)<<" failures="<<nz[off]<<endl;
            tests+=checks;
            failures+=nz[off];
            if(nz[off]){
                for(int i=off;i<n;i+=25) if(b[i]){cout<<"first failure "<<i<<" "<<(b[i]+5)%5<<endl;break;}
            }
        }
    }
    cout<<"progression tests="<<tests<<" failures="<<failures<<endl;
    mark("done");
    return failures!=0;
}
