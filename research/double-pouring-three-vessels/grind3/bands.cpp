#define BANDS
#include "check.cpp"
#include <thread>
#include <map>
using W=unsigned long long;
using Key=pair<I,I>;
set<Key> extra;
void verifyRows(string path){
    prepare();
    ifstream f(path);
    require(f.good(),"no extension data");
    string line;
    while(getline(f,line)){
        istringstream in(line); I B,q;int size,p,d;string rest;
        require(bool(in>>B>>q>>size>>p>>d)&&!(in>>rest),"input format");
        try{
            Row{}.extension(B,q,size,p,d);
        }catch(const exception& e){
            cerr<<line<<" "<<e.what()<<endl; throw;
        }
        require(extra.emplace(B,q).second,"duplicate");
    }
}
// The reference lists are the outputs of G's --band verifier on its own inputs.
// Form one table per distinct modulus per row. Batch up to 64 rows at a time.
struct Mod {
    I h;
    vector<unsigned char> bad;
};
struct Old {
    int low,high;
    vector<Mod> tests;
    bool blocked(I q) const {
        for(const Mod &m:tests)if(m.bad[q%m.h])return true;
        return false;
    }
};
struct Group {
    struct Mask {
        I h;
        W end;
        vector<W> mask;
    };
    vector<int> ids;
    vector<Mask> columns;
    void build(const vector<Old>& rows) {
        stable_sort(ids.begin(),ids.end(),[&](int a,int b){return rows[a].tests.size()<rows[b].tests.size();});
        map<int,Mask> byMod;
        for(int i=0;i<64;i++){
            const auto& list=rows[ids[i]].tests;
            for(const auto &x:list){
                Mask& c=byMod[x.h];c.h=x.h;c.mask.resize(x.h);
                for(int j=0;j<x.h;j++)if(x.bad[j])c.mask[j]|=1ULL<<i;
            }
            byMod[list.back().h].end|=1ULL<<i;
        }
        for(auto& [h,col]:byMod)columns.push_back(move(col));
    }
    bool covers(I q,const vector<Old>& rows) const {
        W live=~0ULL;
        for(const auto &c:columns){
            live&=~c.mask[q%c.h];
            if(live&c.end)return true;
            if(!live)break;
        }
        for(size_t i=64;i<ids.size();i++)if(!rows[ids[i]].blocked(q))return true;
        return false;
    }
};
vector<Old> getRows(string files[],I B){
    vector<Old> rows;
    ifstream data(files[0]),output(files[1]);
    int l,r,a,p,d;
    while(data>>l>>r>>a>>p>>d){
        require(l>=50000&&l<r&&r<=56000&&a>=3&&a<=255,"original family bounds");
        Old t{l,r,{}};
        int count;
        require(bool(output>>count)&&count>0,"original exclusion count");
        for(int j=0;j<count;j++){
            int h,b;
            require(bool(output>>h>>b)&&h>1&&h<=2048&&b>=0&&b<h,"exclusion");
            if(t.tests.empty()||t.tests.back().h!=h)t.tests.push_back({h,vector<unsigned char>(h)});
            t.tests.back().bad[(b*B)%h]=1;
        }
        rows.push_back(move(t));
    }
    string rest;
    require(rows.size()==4381&&!(output>>rest),"original list");
    return rows;
}
constexpr int wheel=3*5*7*11*13*17, sizeBits=1<<20;
vector<W> pre(wheel);
vector<int> primes;
void setup(){
    for(int x=0;x<wheel;x++){
        if(gcd(2*x+1,wheel)>1)continue;
        for(int i=x;i<wheel*64;i+=wheel)pre[i/64]|=1ULL<<(i%64);
    }
    vector<bool> composite(1<<22);
    for(I p=3;p<(1<<22);p+=2)if(!composite[p]){
        if(p>17)primes.push_back(p);
        for(I v=p*p;v<(1<<22);v+=2*p)composite[v]=true;
    }
}
void band(string files[],int exponent,int workers,ostream* output=nullptr){
    I B=1LL<<exponent;
    auto rows=getRows(files,B);
    vector<Group> bins(6000);
    for(int i=0;i<int(rows.size());i++)
        for(int j=rows[i].low;j<rows[i].high;j++)bins[j-50000].ids.push_back(i);
    for(auto &g:bins){
        require(g.ids.size()>=64,"bin size");
        g.build(rows);
    }
    I start=5*B,end=(28*B-1)/5;
    if(exponent>=42)start=end-(end&1)-(1LL<<36);
    vector<I> counts(workers);
    vector<vector<I>> misses(workers);
    auto scan=[&](int w){
        I low=start+2*((end-start+1)/2*w/workers);
        I stop=start+2*((end-start+1)/2*(w+1)/workers);
        vector<I> next;
        I base=low/128*128;
        for(I p:primes){
            if(p*p>stop || (exponent>=42 && p>(1<<18)))break;
            I t=(base+p-1)/p;
            next.push_back((t+(t%2==0))*p);
        }
        vector<W> bits(sizeBits/64);
        for(;base<stop;base+=2*sizeBits){
            int x=base/128%wheel,n=min(wheel-x,int(bits.size()));
            copy_n(pre.data()+x,n,bits.data());copy_n(pre.data(),bits.size()-n,bits.data()+n);
            for(unsigned i=0;i<next.size();i++){
                int j=(next[i]-base)/2;
                for(;j<sizeBits;j+=primes[i])bits[j>>6]&=~(1ULL<<(j%64));
                next[i]=base+2*j+1;
            }
            for(int i=0;i<sizeBits/64;i++)for(W m=bits[i];m;m&=m-1){
                I q=base+128*i+2*countr_zero(m)+1;
                if(q<=low||q>=stop)continue;
                counts[w]++;
                const auto& group=bins[I(Z(10000)*q/B)-50000];
                if(!group.covers(q,rows))misses[w].push_back(q);
            }
        }
    };
    vector<thread> pool;
    for(int i=0;i<workers;i++)pool.emplace_back(scan,i);
    for(auto &job:pool)job.join();
    int n=0;
    for(auto &v:misses)for(I q:v){
        if(output)*output<<B<<" "<<q<<"\n";
        else require(extra.erase({B,q})==1,"uncovered prime "+to_string(q));
        n++;
    }
    cout<<"M-e = "<<exponent<<", "<<accumulate(counts.begin(),counts.end(),0LL)
        <<(exponent>=42?" sieve survivors, ":" primes, ")<<n<<" requiring the supplement"<<endl;
}
int main(int argc,char**argv){
    try{
        if(argc==4 && string(argv[1])=="--table"){
            verifyRows(argv[2]);
            ifstream f(argv[3]);
            require(f.good(),"missing prime keys");
            I B,q;
            while(f>>B>>q)require(extra.erase({B,q})==1,"uncovered prime "+to_string(q));
            require(f.eof()&&extra.empty(),"incomplete comparison");
            cout<<"Verified supplementary rows against the prime keys"<<endl;
            return 0;
        }
        bool keys=argc==8 && string(argv[7])=="--keys";
        require(argc==7||keys,"usage: bands old lists supplement low high workers");
        string files[]={argv[1],argv[2]};
        int first=stoi(argv[4]),last=stoi(argv[5]),workers=stoi(argv[6]);
        require(first>=38&&last<=52&&first<=last&&1<=workers&&workers<=5,"band options");
        ofstream output;
        if(keys){
            output.open(argv[3]);
            output.exceptions(ios::badbit|ios::failbit);
        }else{
            verifyRows(argv[3]);
            cout<<"Verified "<<extra.size()<<" supplementary rows"<<endl;
        }
        setup();
        for(int i=first;i<=last;i++)band(files,i,workers,keys?&output:nullptr);
        if(keys)output.close();
        require(extra.empty(),"unused rows");
    }catch(const exception& e){cerr<<"Rejected: "<<e.what()<<"\n";return 1;}
}
