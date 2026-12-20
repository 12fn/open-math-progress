// All survivors revisited. Use coprime progressions mod 30 and an
// initial selector at small moduli followed by row-by-row tests.
#define SCAN
#include "counts.cpp"
#include <fstream>
#include <map>
#include <set>
#include <sstream>
using namespace std;
const int grid=3*5*7*11*13;
int phi[2049];
struct Rule {
    int h;
    vector<unsigned char> bad;
    int blocked;
    bool operator<(const Rule& t)const{
        return blocked*phi[t.h]>t.blocked*phi[h];
    }
};
struct Row {
    I first,last;
    vector<Rule> full,rest;
    double score=1;
    bool matches(I q,bool partial)const{
        for(auto &c:partial?rest:full)if(c.bad[q%c.h])return false;
        return true;
    }
};
struct Area {
    I last;
    vector<Row*> rows;
    vector<W> candidates;
    bool accepts(I q)const{
        W options=candidates[q%grid];
        while(options){
            const Row *r=rows[countr_zero(options)];
            if(r->matches(q,true))return true;
            options&=options-1;
        }
        for(size_t i=64;i<rows.size();i++)if(rows[i]->matches(q,false))return true;
        return false;
    }
};
struct Classify {
    vector<Row> rows;
    vector<Area> areas;
    set<I> supplement;
    size_t pos=0;
    int misses=0;
    Classify(int K){
        const I B=1LL<<K;
        const I end=28*B/5;
        const I start=K<42?5*B+1:(end|1)-(1LL<<36);
        ifstream file(K>=42?"../upper.txt":"../b"+to_string(K)+".txt");
        I b,q,a,c,d;
        while(file>>b>>q>>a>>c>>d)if(b==B&&(!part||q%3==part))assert(supplement.insert(q).second);
        assert(file.eof()&&!supplement.empty());
        set<I> cuts={start,end+1};
        ifstream old("lists");
        for(auto name:{"chains","more","last"}){
            ifstream f(string("../../grind2/")+name+".txt");
            int x,y;
            while(f>>x>>y>>a>>c>>d){
                Row r;
                // Work in integer q coordinates. Clipping is inclusive.
                r.first=max(start,I((__int128(B)*x+9999)/10000));
                r.last=min(end,I(__int128(B)*y/10000));
                int n;assert(old>>n);
                map<int,Rule> tests;
                while(n--){
                    int h,v;assert(old>>h>>v);
                    assert(h%2 && h>1 && h<=2048 && 0<=v && v<h);
                    auto &m=tests[h];m.h=h;m.bad.resize(h);
                    m.bad[((B%h)*v)%h]=1;
                    if(gcd(h,v)==1)m.blocked++;
                }
                if(r.first>r.last)continue;
                cuts.insert(r.first);cuts.insert(r.last+1);
                for(auto &[h,t]:tests){
                    r.full.push_back(t);
                    if(grid%h){
                        r.rest.push_back(t);
                        r.score*=double(phi[h]-t.blocked)/phi[h]; // ordering only
                    }
                }
                sort(r.rest.begin(),r.rest.end());sort(r.full.begin(),r.full.end());
                rows.push_back(move(r));
            }
            assert(f.eof());
        }
        string leftover;assert(!(old>>leftover));
        sort(rows.begin(),rows.end(),[](auto &a,auto &b){return a.score>b.score;});
        for(auto it=cuts.begin();next(it)!=cuts.end();++it){
            Area z;z.last=*next(it)-1;
            for(auto &r:rows)if(r.first<=*it && z.last<=r.last)z.rows.push_back(&r);
            assert(z.rows.size()>=64);
            z.candidates.assign(grid,~W(0));
            // Precompute which rows remain eligible after EXACTLY
            // the moduli dividing grid. All others are tested individually.
            for(int i=0;i<64;i++)for(auto &rule:z.rows[i]->full)if(grid%rule.h==0)
                for(int h=0;h<rule.h;h++)if(rule.bad[h])
                    for(int n=h;n<grid;n+=rule.h)z.candidates[n]&=~(W(1)<<i);
            areas.push_back(move(z));
        }
    }
    void operator()(I q){
        if(pos>0&&q<=areas[pos-1].last)pos=0;
        while(q>areas[pos].last)pos++;
        if(areas[pos].accepts(q))return;
        assert(supplement.erase(q)==1);
        ++misses;
    }
};
int main(int argc,char** argv){
    assert(argc==3||argc==4);
    if(argc==4){part=atoi(argv[3]);assert(part==1||part==2);}
    for(int i=1;i<=2048;i++)for(int j=0;j<i;j++)phi[i]+=gcd(i,j)==1;
    for(int K=atoi(argv[1]);K<=atoi(argv[2]);K++){
        I lim=K<42?I(sqrt(28*(1LL<<K)/5))+1:1<<18;
        if(K<42)assert(lim*lim>28*(1LL<<K)/5);
        vector<bool> composite(lim+1);
        primes.clear();
        for(I i=2;i<=lim;i++)if(!composite[i]){
            for(I v=i*i;v<=lim;v+=i)composite[v]=true;
            if(i>41)primes.push_back(i);
        }
        Classify test(K);
        I answer=strip(K,test);
        assert(test.supplement.empty());
        cout<<K<<" "<<answer<<" "<<test.misses<<endl;
    }
}
