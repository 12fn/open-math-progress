// For each D, first test the projection to t mod 45. If inconclusive,
// solve the disjunctions with an explicit CRT accumulator.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
using W=uint64_t;
using Opt=pair<int,int>; // modulus, residue
struct Group{
    int h;
    vector<W> projection;
    vector<vector<Opt>> permitted;
    Group(int m,set<int> targets,bool factor):h(5*m),projection(h),permitted(h){
        // Use the order of 16 modulo 5m, even for nonunit starts.
        int period=1;
        for(int v=16%h;v!=1;v=v*16%h)++period;
        int g=gcd(period,45);
        for(int mu=0;mu<4;mu++){
            int b=1<<mu;
            for(int r=0;r<period;r++,b=b*16%h){
                W mask=0;
                for(int j=r%g;j<45;j+=g) mask|=W(1)<<j;
                // Evaluate q=(28B-D)/5 mod m at all possible residues of q/B.
                for(int c=0;c<m;c++)if(factor?c!=0:targets.count(c)){
                    int d=((28-5*c)*b%h+h)%h;
                    projection[d]|=mask;
                    permitted[d].emplace_back(period,r);
                }
            }
        }
    }
};
struct Test{
    vector<Group> group;
    W mask(int d)const{
        W ok=0;
        for(auto& g:group)ok|=g.projection[d%g.h];
        return ok;
    }
};
vector<Test> tests;
I steps=0;
bool compatible(int d,int stop,I t,I m){
    ++steps;
    vector<pair<I,I>> best,cur;
    for(int i=0;i<stop;i++){
        bool done=false;
        cur.clear();
        for(auto &g:tests[i].group){
            for(auto [p,r]:g.permitted[d%g.h]){
                int a=gcd(I(p),m);
                if((r-t)%a)continue;
                if(p==a){done=true;break;}
                I y=t;
                while(y%p!=r)y+=m;
                cur.emplace_back(y,m*(p/a));
            }
            if(done)break;
        }
        if(done)continue;
        if(cur.empty())return false;
        if(best.empty()||cur.size()<best.size())best.swap(cur);
    }
    if(best.empty())return true;
    for(auto [y,n]:best)if(compatible(d,stop,y,n))return true;
    return false;
}
bool check(int d,int stop){
    W bits=(W(1)<<45)-1;
    for(int i=0;i<stop;i++){
        bits&=tests[i].mask(d);
        if(!bits)return true;
    }
    for(;bits;bits&=bits-1)if(compatible(d,stop,countr_zero(bits),45))return false;
    return true;
}
int main(){
    string s;
    for(int i=0;i<4381;i++)assert(getline(cin,s));
    for(int i=0;i<206;i++){
        assert(getline(cin,s));
        istringstream in(s);
        int e,l,r,a,p,d,h,b;
        in>>e>>l>>r>>a>>p>>d;
        assert(!e&&l==55999&&r==56000);
        map<int,set<int>> by;
        if(!p)by[a].insert(0);
        while(in>>h>>b)if(gcd(h,b)==1)by[h].insert(b);
        tests.emplace_back();
        for(auto& [m,values]:by)tests.back().group.emplace_back(m,values,!p);
    }
    __int128 period=45;
    for(auto& test:tests)for(auto& g:test.group)for(auto& alternatives:g.permitted)
        for(auto [p,r]:alternatives){
            period*=p/gcd(I(period),I(p)); assert(period<(I(1)<<62));
        }
    cout<<"common period "<<I(period)<<endl;
    int total=0,first=0,early=0,late=0;
    for(int d=1;d<41943040;d+=2)if(d%5){
        if(!first&&!check(d,142))first=d;
        if(d<327680)assert(!first);
        if(d<10485760){
            early+=!check(d,142);
            assert(check(d,194));
        }else late+=!check(d,194);
        assert(check(d,206));
        total++;
        if(total%2097152==0)cout<<total<<" checked, CRT nodes "<<steps<<endl;
    }
    assert(total==16777216&&first==445457);
    cout<<"NOTES gaps under 10485760 (142 rows): "<<early
        <<", above (194 rows): "<<late<<endl;
    assert(early==53&&late==11);
    cout<<"smallest needing new rows "<<first<<endl;
}
