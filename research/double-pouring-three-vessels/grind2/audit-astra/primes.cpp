// Odd-only segmented sieve. For each B, precompute forbidden q mod h as bit
// vectors. Select families by exact integer interval changes along q.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using ll=long long;
struct Constraint {
    int h;
    vector<unsigned long long> bad;
};
struct Row {
    ll left,right,a,p,d;
    map<int,vector<int>> residues;
    vector<Constraint> test;
    void configure(ll B){
        test.clear();
        for(auto &[h,r]:residues){
            Constraint s{h,vector<unsigned long long>((h+63)/64)};
            for(int x:r){
                int b=B*x%h;
                s.bad[b/64]|=1ULL<<(b%64);
            }
            test.push_back(move(s));
        }
        sort(test.begin(),test.end(),[&](auto &x,auto &y){
            return residues.at(x.h).size()*y.h>residues.at(y.h).size()*x.h;
        });
    }
    bool permits(ll q)const{
        if(a>=q&&gcd(a,q)!=1)return false;
        for(const auto &s:test){
            int t=q%s.h;
            if((s.bad[t/64]>>(t%64))&1)return false;
        }
        return true;
    }
};
int main(){
    ifstream input("../chains.txt"),report("families.out");
    vector<Row> rows;
    for(;;){
        Row r;
        if(!(input>>r.left>>r.right>>r.a>>r.p>>r.d))break;
        int n;assert(report>>n);
        while(n--){
            int h,b;assert(report>>h>>b);
            assert(1<h&&h<=2048&&h%2&&0<=b&&b<h);
            r.residues[h].push_back(b);
        }
        rows.push_back(move(r));
    }
    assert(input.eof()&&rows.size()==3097);
    vector<int> primes;
    for(int x=3;x<65536;x+=2){
        bool ok=true;
        for(int y:primes){
            if(y*y>x)break;
            if(x%y==0){ok=false;break;}
        }
        if(ok)primes.push_back(x);
    }
    assert(primes.size()==6541);
    ll count=0,checks=0,firstLast=0;
    vector<ll> timesUsed(rows.size());
    ofstream samples("selected.dat");
    for(int power=0;power<=29;power++){
        ll B=1LL<<power;
        // Real open band has no integer upper endpoint.
        ll high=28*B/5,low=(5*B+1)|1;
        assert(high<(1LL<<32)&&28*B%5);
        if(low>high)continue;
        for(auto &r:rows)r.configure(B);
        // Divide the search at every change of admissible bands.
        vector<ll> events={low,high+1};
        for(const auto &r:rows){
            events.push_back((r.left*B+9999)/10000);
            events.push_back((r.right*B)/10000+1);
        }
        sort(events.begin(),events.end());
        vector<int> eligible;
        ll next=low,saved=count;
        const int size=131072;
        for(ll start=low;start<=high;start+=2*size){
            vector<unsigned char> marked(size);
            for(ll p:primes){
                if(p*p>high)break;
                ll r=max(p,(start+p-1)/p)|1;
                for(ll i=(r*p-start)/2;i<size;i+=p)marked[i]=1;
            }
            for(int i=0;i<size;i++){
                ll q=start+2*i;
                if(q>high)break;
                if(marked[i])continue;
                if(q>=next){
                    next=*upper_bound(events.begin(),events.end(),q);
                    eligible.clear();
                    for(int j=0;j<(int)rows.size();j++)
                        if(rows[j].left*B<=q*10000&&q*10000<=rows[j].right*B)eligible.push_back(j);
                }
                ++count;
                bool covered=false;
                for(int j:eligible){
                    checks++;
                    if(!rows[j].permits(q))continue;
                    ++timesUsed[j];covered=true;
                    if(j==3096&&!firstLast)firstLast=q;
                    if(power<=15){
                        auto &r=rows[j];
                        ll n=q<<(max(12,power)-power);
                        ll b=r.a*((n*r.p)/r.d)-((r.a*r.p)/r.d)*n;
                        samples<<max(12,power)<<" "<<n<<" "<<r.a<<" "<<b<<"\n";
                    }
                    break;
                }
                if(!covered){cerr<<"hole "<<q<<endl;return 1;}
            }
        }
        cout<<"M-e "<<power<<" primes "<<count-saved<<endl;
    }
    cout<<"total "<<count<<" first requiring last family "<<firstLast
        <<" family tests "<<checks<<" distinct selected "<<count_if(timesUsed.begin(),timesUsed.end(),[](ll n){return n>0;})<<endl;
    assert(firstLast==1438594603&&count==30641907);
}
