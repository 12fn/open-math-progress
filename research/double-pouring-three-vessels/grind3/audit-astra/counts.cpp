// Independent counts. The complete bands use combinatorial prime
// counting, no segmented sieve. The incomplete bands use separate
// arrays per residue mod 30, with no reference to the family tables.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <cmath>
#include <cstdint>
#include <cassert>
#include <bit>
using namespace std;
using I=long long;
using W=uint64_t;

I pi(I x){
    int r=sqrt(x);
    assert(I(r)*r<=x && I(r+1)*(r+1)>x);
    // S(v) counts integers 2..v that are prime or have no prime
    // factor below the current prime. Store v=i and v=floor(x/i).
    vector<I> small(r+1),big(r+1);
    for(int i=1;i<=r;i++)small[i]=i-1,big[i]=x/i-1;
    for(int p=2;p<=r;p++)if(small[p]>small[p-1]){
        I pp=I(p)*p,before=small[p-1];
        int limit=min<I>(r,x/pp);
        int i=1;
        for(;i<=r/p && i<=limit;i++)big[i]-=big[i*p]-before;
        for(;i<=limit;i++)big[i]-=small[x/(I(i)*p)]-before;
        for(int n=r;n>=pp;n--)small[n]-=small[n/p]-before;
    }
    return big[1];
}
vector<int> primes;
int part=0;
struct Presieve{
    I m;
    vector<W> words;
    Presieve(I p):m(p),words(p) {
        for(I n=0;n<64*m;n++)if(gcd(n,m)==1)
            words[n/64]|=W(1)<<(n%64);
    }
    // A word starting at index z coprime to m means gcd(z+i,m)=1.
    // Solve 64*j = z (mod m) by repeated halving.
    I start(I z)const{
        z%=m;
        for(int i=0;i<6;i++)z=(z+(z%2)*m)/2;
        return z;
    }
};
template<class Check> I strip(int K,Check&& check){
    const I B=1LL<<K,top=28*B/5;
    // Submitted wider domain, inclusive odd endpoints
    I left=(top|1)-(1LL<<36),right=(top-1)|1;
    if(top&1)right=top;
    if(K<42)left=5*B+1;
    I ans=0;
    static Presieve a(7*11*13*17),b(19*23*29),c(31*37*41);
    static constexpr int block=1<<20;
    vector<W> bits(block/64);
    for(int r:{1,7,11,13,17,19,23,29}){
        if(part && r%3!=part)continue;
        // Numbers of the form 30*i+r. Work with consecutive i.
        I lo=(left-r+29)/30,hi=(right-r)/30;
        vector<int> skip;
        for(int p:primes){
            I j=lo;
            // Find the unique multiple with the prescribed residue.
            I k=(30*j+r+p-1)/p;
            while((k*p)%30!=r)k++;
            skip.push_back((k*p-r)/30-j);
        }
        auto initial=[&](const Presieve& pre){
            I v=r;while(v%30)v+=pre.m;
            return pre.start(lo+v/30);
        };
        auto u=initial(a),v=initial(b),w=initial(c);
        for(I base=lo;base<=hi;base+=block){
            int count=min<I>(block,hi-base+1),len=(count+63)/64;
            int pos=0;
            while(pos<len){
                int n=min<I>({len-pos,a.m-u,b.m-v,c.m-w});
                for(int i=0;i<n;i++)bits[pos+i]=a.words[u+i]&b.words[v+i]&c.words[w+i];
                u=(u+n)%a.m;v=(v+n)%b.m;w=(w+n)%c.m;pos+=n;
            }
            for(size_t i=0;i<primes.size();i++){
                int k=skip[i];
                for(;k<count;k+=primes[i])bits[k/64]&=~(W(1)<<(k%64));
                skip[i]=k-count;
            }
            if(count%64)bits[len-1]&=(W(1)<<(count%64))-1;
            for(int j=0;j<len;j++){
                ans+=popcount(bits[j]);
                if constexpr(!is_same_v<Check,nullptr_t>){
                    for(W word=bits[j];word;word&=word-1){
                        I q=30*(base+64*j+countr_zero(word))+r;
                        check(q);
                    }
                }
            }
        }
    }
    return ans;
}
#ifndef SCAN
int main(){
    vector<bool> ok(1<<18,true);
    for(int i=2;i<(1<<18);i++)if(ok[i]){
        for(int j=2*i;j<(1<<18);j+=i)ok[j]=false;
        if(i>41)primes.push_back(i);
    }
    assert(pi(1000000)==78498);
    for(int K=38;K<=52;K++){
        I B=1LL<<K;
        I total=K<=41?pi(28*B/5)-pi(5*B):strip(K,nullptr);
        cout<<K<<" "<<total<<endl;
    }
}
#endif
