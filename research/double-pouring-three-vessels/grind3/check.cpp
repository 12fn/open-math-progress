// Independent forward enumeration. See proof.md for bounds.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z = __int128;
using I = long long;
void require(bool ok, string s) { if(!ok) throw runtime_error(s); }
int mod(Z v,int h) { return (v%h+h)%h; }
int odd(int v) { return v/(v&-v); }
int inverse(int v,int h) {
    int x=0,y=1,b=h;
    while(v){
        int k=b/v; b-=v*k; swap(b,v);
        x-=y*k; swap(x,y);
    }
    require(b==1,"inverse"); return mod(x,h);
}
using Vec = array<int,3>;
using Matrix = array<Vec,3>;
struct Segment {
    int low,high,u,v,w;
    auto operator<=>(const Segment&) const = default;
};
constexpr int maxA=511, maxL=11;
vector<Segment> bank[maxL+1];
void append(Matrix A,Vec P,int s,int i,int j){
    for(int t=0;t<3;t++){
        A[j][t]-=A[i][t]; A[i][t]*=2;
    }
    P[i]+=P[j];
    for(int t=0;t<3;t++)if(t!=i)P[t]*=2;
    if(5*min({P[0],P[1],P[2]})>maxA)return;
    for(int r=0;r<3;r++){
        int x=(r+1)%3,y=(r+2)%3;
        int lo=2*P[r],hi=P[x]+P[y];
        if(lo>hi)swap(lo,hi);
        if(lo==hi || lo*5>2*maxA)continue;
        int w=A[y][2]-A[x][2];
        int u=A[x][0]-A[y][0]+w,v=A[x][1]-A[y][1]+w;
        require(v!=0,"vertical inconsistency");
        int g=gcd(gcd(u,v),w)*(v>0?1:-1);
        bank[s].push_back({lo,hi,u/g,v/g,w/g});
    }
    if(s<maxL)for(int p=0;p<3;p++)for(int q=0;q<3;q++)if(p!=q)append(A,P,s+1,p,q);
}
void prepare(){
    Matrix A={Vec{1,0,0},Vec{0,1,0},Vec{0,0,1}};
    append(A,A[0],1,1,0);
    for(auto &v:bank){
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
    }
}
struct Row {
    int M0,a,r,c,d;
    bool uniform;
    // Nonzero B selects an exact ratio from the extension bands.
    I B=0, q=0;
    int period=3;
    int valuation=10;
    int target=0; // positive for the periodic valuation rows
    set<pair<int,int>> banned;
    void record(int u,int v,int w,int R,I T,int H,bool tail){
        int z=(w-v*R)/a,h=odd(v);
        if(gcd(z,h)>1)return;
        int b=mod(Z(u)*inverse(mod(Z(z)*T*H,h),h),h);
        if(!uniform||target){
            if(gcd(b,h)==1){
                int y=b;
                do{
                    banned.emplace(h,y);
                    if(!tail)break;
                    y=y*inverse(1<<period,h)%h;
                }while(y!=b);
            }
            return;
        }
        I num=B?q:688650664411LL, den=B?B:(1LL<<37);
        int t=b;
        do {
            require(mod(Z(num)-Z(den)*t,h)!=0,"chain collision at modulus "+to_string(h));
            t=t*inverse(1<<period,h)%h;
        }while(tail&&t!=b);
    }
    void phase(int k,int l,int C,int R0,bool tail){
        I T=1LL<<k;
        int H=1<<l;
        I scale=uniform?10000:1,lo=uniform?50105:5,hi=uniform?50106:5;
        if(B)scale=B,lo=hi=q;
        if(B>=(1LL<<42)){
            scale=1LL<<37;
            lo=I(Z(q)*scale/B);hi=lo+1;
        }
        if(target)lo=(target==5446?53183:2500*target),hi=lo+1;
        int D=uniform&&!B&&!target?10:11;
        if(Z(a)*scale>=Z(hi)*T*H)return;
        // Index feasible small-vessel events by the required residue R.
        vector<vector<I>> small(a);
        I center=Z(C)*T/d;
        int radius=2*a/(5*H)+2;
        // Refine a periodic test only below the extra cutoff depth.
        auto refine=[&](I m,int v,int w,I& left,I& right,Z& J,Z& slack){
            if(!target||k>19||l>11||v*m+w==0)return true;
            int t=valuation+countr_zero((unsigned long long)(v*m+w));
            int s=t-countr_zero(unsigned(v)),j=40+valuation-k-l;
            if(t>=j||s>=k)return true;
            if(s<0)return false;
            J=Z(1)<<j; left=m>>s<<s; right=left+(1LL<<s);
            slack=Z(T)*(1<<s)*v*scale*a*d;
            return true;
        };
        for(I m=center-radius;m<=center+radius;m++){
            if(!tail && (m<0||m>=T))continue;
            int R=mod(Z(T)*R0-m,a);
            Z diff=Z(C)*T-Z(m)*d;
            // theta*T= (v*diff-w*d)*H*nu*T/(a*d*v)+m+u/v.
            auto possible=[&](int u1,int u2,int v,int w,bool forced){
                I left=0,right=T;
                if(!uniform&&forced){
                    int s=w?valuation-1:(m?valuation+countr_zero((unsigned long long)m):k);
                    if(s<k) { left=m>>s<<s; right=left+(1LL<<s); }
                }
                Z base=Z(scale)*a*d;
                Z t=(v*diff-Z(w)*d)*H;
                Z L=t*lo,J=t*hi;
                if(L>J)swap(L,J);
                Z factor=1,slack=0;
                if(forced&&u2!=0&&!refine(m,v,w,left,right,factor,slack))return false;
                bool above=(L*T+(Z(m-right)*v+u1)*base)*factor>slack;
                bool below=(J*T+(Z(m-left)*v+u2)*base)*factor< -slack;
                if(tail){
                    above &= L+Z(C-d)*scale*a*v>0;
                    below &= J+Z(C)*scale*a*v<0;
                }
                return !above&&!below;
            };
            if((2*R-1)%a==0&&possible(1,1,2,1,true)){
                require(l<=D,"pair depth"); record(1,2,1,R,T,H,tail);
            }
            if(possible(-1,0,1,0,k>=11)){
                require(l<=D,"reversal depth at k="+to_string(k));
                if(Z(hi)*T*H>=2*a*scale&&!R&&possible(-1,-1,1,0,k>=11))record(-1,1,0,R,T,H,tail);
                small[R].push_back(m);
            }
        }
        if(l>D)return;
        if(all_of(small.begin(),small.end(),[](const auto& x){ return x.empty(); }))return;
        for(int s=1;s<=l;s++) {
            I factor=T<<(l-s);
            for(auto [i,j,u,v,w]:bank[s]){
                if(Z(i)*lo*factor>2*a*scale||((!uniform||target)&&Z(i)*lo*factor==2*a*scale))break;
                if(Z(j)*hi*factor<2*a*scale)continue;
                int g=gcd(v,a);if(w%g)continue;
                int stride=a/g,first=mod(Z(w/g)*inverse(v/g,stride),stride);
                for(int R=first;R<a;R+=stride)for(I m:small[R]){
                    Z diff=Z(C)*T-Z(m)*d;
                    Z L=(diff*v-Z(w)*d)*H*lo,J=(diff*v-Z(w)*d)*H*hi;
                    if(L>J)swap(L,J);
                    I left=0,right=T;
                    if(!uniform&&k>=11){
                        require(w==0,"through origin");
                        int z=m?valuation+countr_zero((unsigned long long)m):k;
                        if(z<k){ left=m>>z<<z;right=left+(1LL<<z); }
                    }
                    Z factor2=Z(scale)*a*d;
                    Z power=1,slack=0;
                    if(!refine(m,v,w,left,right,power,slack))continue;
                    if((L*T+(Z(m-right)*v+u)*factor2)*power>slack&&(!tail||L+Z(C-d)*scale*a*v>0))continue;
                    if((J*T+(Z(m-left)*v+u)*factor2)*power< -slack&&(!tail||J+Z(C)*scale*a*v<0))continue;
                    record(u,v,w,R,T,H,tail);
                }
            }
        }
    }
    void extension(I power,I prime,int size,int numerator,int denominator){
        uniform=true; B=power; q=prime; a=size; d=denominator;
        require((B==(1LL<<38)||B==(1LL<<39)||B==(1LL<<40)||B==(1LL<<41)||(B>=(1LL<<42)&&B<=(1LL<<52)&&has_single_bit((unsigned long long)B)))&&5*B<q&&5*q<28*B,"extension band");
        require(a>=3&&a<=511&&a%2&&gcd(q,I(a))==1,"size");
        require(0<numerator&&numerator<d&&d<=1<<22,"fraction");
        c=a*numerator%d; r=mod(-(a*numerator/d),a);
        require(c>0&&2*c<=d,"initial fraction");
        int start=max(9,int(countr_zero(unsigned(d))));
        period=1;
        while(period<=10&&((1<<period)-1)%odd(d))period++;
        require(start<=16&&period<=10,"period");
        for(int k=0;k<start+period;k++)for(int l=0;l<=12;l++){
            phase(k,l,c,r,k>=start);
            phase(k,l,d-c,1-r,k>=start);
        }
    }
    void run(){
        require(7<=a&&a<=maxA&&a%2&&r>=0&&r<a&&c>0&&2LL*c<=d,"parameters");
        if(uniform){
            require(a==163&&d==114688&&gcd(a,688650664411LL)==1,"chain parameters");
            require(mod(Z(c)-Z(r)*d,a)==0,"period");
        } else {
            int off=1024*(M0<1000?13:1);
            require(mod(Z(c)*off,a)!=0,"odd denominator");
        }
        for(int k=0;k<=(uniform?16:42);k++)for(int l=0;l<=(uniform?11:12);l++){
            bool tail=uniform&&k>=14;
            phase(k,l,c,r,tail);
            phase(k,l,d-c,1-r,tail);
        }
    }
};
#ifndef BANDS
int main(int argc,char**argv){
    try{
        require(argc==3,"usage: check chain.txt ten.txt");
        prepare();
        for(int file=1;file<=2;file++){
            ifstream in(argv[file]);require(in.good(),"missing file");
            string line;
            while(getline(in,line)){
                istringstream f(line);
                Row x{};x.uniform=file==1; int p;string extra;
                require(bool(f>>x.M0>>x.a>>x.r>>x.c>>p)&&!(f>>extra),"format");
                if(x.uniform)require(!x.M0&&p==114688,"denominator"),x.d=p;
                else{
                    require(0<=p&&p<=19,"power"); x.d=x.a<<p;
                }
                try{x.run();}
                catch(const exception& e){cerr<<line<<" ";throw;}
                cout<<x.M0;
                for(auto [h,b]:x.banned)cout<<" "<<h<<" "<<b;
                cout<<'\n';
            }
        }
    }catch(const exception& e){cerr<<"Rejected: "<<e.what()<<"\n";return 1;}
}
#endif
