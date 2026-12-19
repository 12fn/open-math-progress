// Independent whole-band check. Sieve odd candidates in compressed bits.
// Sweep exact closed row endpoints. Evaluate the first 64 active rows
// simultaneously by modulus, with direct fallback for every other row.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using W=uint64_t;
constexpr int small=17, stride=1<<21;
struct Family{
    I L,R,a,p,d;
    vector<pair<int,int>> bad;
    bool works(I q,I B)const{
        if(a%q==0 || L*B>10000*q||R*B<10000*q)return false;
        for(auto [h,b]:bad)if((q-B*b)%h==0)return false;
        return true;
    }
};
vector<Family> rows;
vector<int> primes;
const int cycle=3*5*7*11*13*17;
W pre[cycle];
void init(){
    for(int p=3;p<(1<<20);p+=2){
        bool prime=true;
        for(int d:primes){if(d*d>p)break;if(p%d==0){prime=false;break;}}
        if(prime)primes.push_back(p);
    }
    assert(primes.size()==82024);
    for(int i=0;i<cycle;i++)for(int j=0;j<64;j++)
        if(gcd(128*i+2*j+1,cycle)==1)pre[i]|=W(1)<<j;
    string s;
    for(int i=0;i<4381;i++){
        assert(getline(cin,s));
        istringstream in(s);
        int e,h,b;Family r;
        in>>e>>r.L>>r.R>>r.a>>r.p>>r.d;
        assert(!e&&r.d);
        while(in>>h>>b)r.bad.emplace_back(h,b);
        rows.push_back(move(r));
    }
}
struct Batch{
    vector<int> list;
    struct Column{I h;vector<W> veto; W finished;};
    vector<Column> columns;
    W start=0;
    void load(const set<int>& active,I B){
        list.assign(active.begin(),active.end());
        int n=min(64,int(list.size()));
        start=n==64?~W(0):((W(1)<<n)-1);
        map<int,vector<W>> masks;
        map<int,W> done;
        for(int i=0;i<n;i++){
            int last=1;
            for(auto [h,b]:rows[list[i]].bad){
                last=max(last,h);
                masks[h].resize(h);
                masks[h][B*b%h]|=W(1)<<i;
            }
            masks[last].resize(last);
            done[last]|=W(1)<<i;
        }
        columns.clear();
        for(auto& [h,v]:masks)columns.push_back({h,move(v),done[h]});
    }
    int hit(I q,I B)const{
        if(q>255){
            W live=start;
            for(const auto& c:columns){
                live&=~c.veto[q%c.h];
                if(live&c.finished)return list[countr_zero(live&c.finished)];
                if(!live)break;
            }
        }
        for(size_t i=q>255?64:0;i<list.size();i++)
            if(rows[list[i]].works(q,B))return list[i];
        return -1;
    }
};
const I gapPrime=688650664411LL;
struct Summary {I count=0,gaps=0;};
Summary check(int b){
    I B=1LL<<b,lo=5*B+1,hi=28*B/5;
    int n=b<30?3097:b<37?4003:4381;
    vector<pair<I,int>> events;
    for(int i=0;i<n;i++){
        const auto& r=rows[i];
        I first=(r.L*B+9999)/10000,last=r.R*B/10000;
        if(first<=last){
            events.emplace_back(first,i+1);events.emplace_back(last+1,-i-1);
        }
    }
    events.emplace_back(LLONG_MAX,0);
    sort(events.begin(),events.end());
    size_t pos=0;set<int> active;Batch test;
    Summary result;
    int oldsize=b<=34?3097:b==35?3533:3756;
    int nextsize=b<=34?3533:b==35?3756:b==36?4003:4381;
    int earlier=0, later=0;
    vector<W> sieve(stride/128);vector<I> next;
    I base=(lo/128)*128;
    for(I p:primes){
        if(p*p>hi)break;
        I q=max(p*p,((base+p-1)/p)*p);
        if(!(q&1))q+=p;
        next.push_back(q);
    }
    for(;base<=hi;base+=stride){
        bool presieved=base>small;
        if(presieved){
            int r=base/128%cycle,n1=min(int(sieve.size()),cycle-r);
            copy_n(pre+r,n1,sieve.begin());
            copy_n(pre,sieve.size()-n1,sieve.begin()+n1);
        }else fill(sieve.begin(),sieve.end(),~W(0));
        for(size_t i=presieved?6:0;i<next.size();i++){
            I j=(next[i]-base)/2;
            int p=primes[i];
            for(;j<stride/2;j+=p)sieve[j>>6]&=~(W(1)<<(j&63));
            next[i]=base+2*j+1;
        }
        for(int i=0;i<stride/128;i++)for(W mask=sieve[i];mask;mask&=mask-1){
            I q=base+i*128+1+2*countr_zero(mask);
            if(q<lo||q>hi)continue;
            if(events[pos].first<=q){
                while(events[pos].first<=q){
                    int id=events[pos++].second;
                    if(id>0)active.insert(id-1);else active.erase(-id-1);
                }
                test.load(active,B);
            }
            int id=test.hit(q,B);
            if(id<0){assert(q==gapPrime&&b==37);result.gaps++;}
            if((result.count&16383)==0 || q<256){
                if(id>=0)assert(rows[id].works(q,B));
                int direct=0;
                while(direct<n&&!rows[direct].works(q,B))direct++;
                assert((direct==n)==(id<0));
            }
            if(b>=30 && (id<0 || id>=oldsize)){
                // The mask method need not return the *first* row.
                int first=0;
                while(first<n&&!rows[first].works(q,B))first++;
                earlier+=first>=oldsize;
                later+=first>=nextsize;
            }
            result.count++;
        }
    }
    cout<<"B=2^"<<b<<" primes="<<result.count<<" uncovered="<<result.gaps<<endl;
    if(b>=30){
        int old[]={480,969,1875,3606,7100,372,350,740};
        cout<<"b="<<b<<" gaps after "<<oldsize<<" rows: "<<earlier
            <<", after "<<nextsize<<": "<<later<<endl;
        assert(earlier==old[b-30]&&later==(b==37));
    }
    return result;
}
int main(int argc,char **argv){
    init();
    if(argc==3){
        for(int b=stoi(argv[1]);b<=stoi(argv[2]);b++)check(b);
        return 0;
    }
    I totals[3]={},gaps=0;
    for(int b=0;b<=37;b++){
        auto s=check(b);totals[(b>=30)+(b>=37)]+=s.count;gaps+=s.gaps;
    }
    assert(totals[0]==30641907&&totals[1]==3154897023LL&&totals[2]==3019151312LL&&gaps==1);
    cout<<"total "<<accumulate(totals,totals+3,0LL)<<" with sole gap "<<gapPrime<<endl;
}
