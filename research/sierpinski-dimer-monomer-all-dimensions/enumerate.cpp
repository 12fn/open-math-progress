// Exact finite check. Emit coefficients of B_n, including binomial factors.
// Load lists are bit sets as described in proof.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Limb=uint64_t;
using Wide=__uint128_t;

struct Nat {
    static constexpr int size=18;
    Limb v[size]={};
    int len=0;
    void addmul(const Nat& x,Limb k){
        if(!k) return;
        Wide carry=0;
        int i=0;
        for(;i<x.len;++i){
            carry+=Wide(x.v[i])*k+v[i];
            v[i]=Limb(carry); carry>>=64;
        }
        while(carry){
            assert(i<size);
            carry+=v[i];
            v[i++]=Limb(carry); carry>>=64;
        }
        len=std::max(len,i);
    }
    std::string decimal() const {
        Nat x=*this;
        std::string s;
        while(x.len){
            Wide rem=0;
            for(int i=x.len-1;i>=0;--i){
                rem=(rem<<64)+x.v[i]; x.v[i]=rem/10; rem%=10;
            }
            s=char('0'+rem)+s;
            if(x.v[x.len-1]==0) --x.len;
        }
        return s.empty()?"0":s;
    }
};
Limb choose[20][20], local[20][20];
using Poly=std::vector<Nat>;
std::vector<Poly> memo;
const Poly& count(unsigned code);

void visit(unsigned todo, unsigned prev, int p, int t, Limb mult, Poly& dest){
    if(!todo){
        assert(p+1+t<=19 && mult<=(1u<<18));
        const Poly& child=count(prev);
        assert(child.size()+1==dest.size());
        Limb a=mult*local[p][t],b=mult*local[p+1][t];
        for(unsigned j=0;j<child.size();++j){
            dest[j].addmul(child[j],a);
            dest[j+1].addmul(child[j],b);
        }
        return;
    }
    int low=std::countr_zero(todo);
    int g=std::countr_one(todo>>low);
    unsigned block=((1u<<g)-1)<<low;
    for(int u=0;u<=g;u++){
        unsigned run=(block|(2u*block))^(1u<<(low+g-u));
        assert(!(prev&run));
        visit(todo^block,prev|run,p,t+g-u,mult*choose[g][u],dest);
    }
}
const Poly& count(unsigned code){
    assert(code<memo.size());
    Poly& dest=memo[code];
    if(dest.empty()){
        dest.resize(std::popcount(code)+1);
        if(!code) {dest[0].len=1; dest[0].v[0]=1;}
        else {
            int p=std::countr_zero(code); // eliminate smallest
            visit((code&(code-1))>>1,0,p,0,1,dest);
        }
    }
    return dest;
}
int main(){
    for(int i=0;i<20;++i){
        choose[i][0]=1;
        for(int j=1;j<=i;++j) choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        local[i][0]=i<2?1-i:(i-1)*local[i-2][0];
    }
    for(int t=1;t<20;++t)
        for(int p=0;p+t<20;++p) local[p][t]=local[p+1][t-1]+local[p][t-1];
    // A binomial product is <= 2^18. Every local coefficient counts a
    // subset of the matchings of K_19, bounded here by 2^40.
    assert(local[0][19]<(1ULL<<40));
    memo.resize(1u<<19);
    for(int n=3;n<=19;++n){
        std::cout<<n;
        for(auto& c:count((1u<<n)-1)) std::cout<<" "<<c.decimal();
        std::cout<<std::endl;
    }
}
