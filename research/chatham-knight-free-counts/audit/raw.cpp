// Exact search over occupancy. Long axis consists of h slices of width w.
// No use of a proposed chess capacity, checkerboard split, or shape rule.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask=__uint128_t;
constexpr int area=100;
int lowbit(Mask x){return uint64_t(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
using Wide=__uint128_t;
string decimal(Wide x) {return x<10 ? to_string((int)x) : decimal(x/10)+char('0'+x%10);}
struct Number {
    static constexpr Wide base=Wide(1000000000000000ULL)*1000000000000000ULL;
    Wide high,low;
    Number(Wide x=0):high(0),low(x){}
    void norm(){high+=low/base;low%=base;assert(high<base);}
    void operator*=(int x){high*=x;low*=x;norm();}
    void operator+=(Number x){high+=x.high;low+=x.low;norm();}
    Number operator-(Number x) const {
        Number out;
        assert(high>x.high || (high==x.high && low>=x.low));
        out.high=high-x.high-(low<x.low);
        out.low=(base+low-x.low)%base;
        return out;
    }
    explicit operator bool() const {return high||low;}
};
string decimal(Number x) {
    string l=decimal(x.low);
    return x.high?decimal(x.high)+string(30-l.size(),'0')+l:l;
}
int solved[area+1][area+1][3]{};
struct Search {
    Mask hit[area][6]{};
    int w,h,omit;
    int best[area+1]{};
    vector<int> slices;
    Number all,pure;
    uint64_t visited;
    pair<int,int> pos(int i, bool transposed) {
        if(transposed) return {i%w,i/w};
        return {i/w,i%w};
    }
    Search(int width,bool tr,int skip): w(width),omit(skip){
        for (int i=0;i<area;i++){
            auto [r,c]=pos(i,tr);
            for (int j=0;j<area;j++) if(i!=j) {
                auto [x,y]=pos(j,tr);
                int a=abs(x-r),b=abs(y-c);
                bool moves[]={x==r-1 && b==1, x==r+1 && b==1,
                              a==b, !a||!b, a==b||!a||!b, max(a,b)==1};
                for(int p=0;p<6;p++) if(moves[p] && p!=skip) hit[i][p]|=Mask(1)<<j;
            }
            if(skip>=0)hit[i][skip]=~Mask(0);
        }
        for(int v=(1<<w)-1;v>=0;v--) slices.push_back(v);
        stable_sort(slices.begin(),slices.end(),[](int v,int u){
            return __builtin_popcount(v)>__builtin_popcount(u);});
    }
    void search(int depth,Mask mask,int count){
        visited++;
        if(depth==h){
            if(count>best[h]){best[h]=count;all=pure=0;}
            if(count==best[h]){
                Number ways=1,pawns=1;
                for(Mask z=mask;z;z&=z-1){
                    int i=lowbit(z),n=0;
                    for(int p=0;p<6;p++){
                        n+=!(hit[i][p]&mask);
                        if(p==1)pawns*=n;
                    }
                    ways*=n;
                }
                assert(ways);
                all+=ways; pure+=pawns;
            }
            return;
        }
        for(int slice:slices){
            int n=count+__builtin_popcount(slice);
            if(n+best[h-depth-1]<best[h]+(omit>=0))break; // no counts needed for one pawn colour
            if(depth+1<h && n>best[depth+1])continue;
            Mask add=Mask(slice)<<(w*depth),m=mask|add;
            // Re-test all old sites as well. A lost option cannot return.
            Mask z=m;
            for(;z;z&=z-1){
                auto &u=hit[lowbit(z)];
                if((m&u[0])&&(m&u[1])&&(m&u[2])&&(m&u[3])&&(m&u[4])&&(m&u[5]))break;
            }
            if(!z)search(depth+1,m,n);
        }
    }
    void run(bool tr){
        for(h=1;h*w<=area;h++){
            int &saved=solved[tr?w:h][tr?h:w][omit+1];
            if(saved){best[h]=saved;continue;}
            // The previous optimum with an empty slice appended is feasible.
            visited=0;all=pure=0;best[h]=best[h-1];
            search(0,0,0);
            saved=best[h];
            if(omit<0)assert(all);else all=pure=0; // two output count fields unused in single-colour runs
            cout<<(tr?w:h)<<" "<<(tr?h:w)<<" "<<omit<<" "<<best[h]<<" "<<decimal(all)<<" "<<decimal(all-pure)<<" "<<visited<<endl;
        }
    }
};
int main(){
    for(int w=1;w<=10;w++) for(bool tr:{false,true})for(int skip:{-1,0,1}){
        Search s(w,tr,skip);s.run(tr);
    }
}
