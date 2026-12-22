#include "joins.hpp"

// Enumerate the full two-factor counter, including wraps, in rank order.
void mixed(const Join& lo,const Join& hi,int g){
    auto L=lo.orbit(), H=hi.orbit();
    int t=lo.f.q*hi.f.q, n=t*t;
    auto dl=lo.extend(g),dh=hi.extend(g);
    auto point=[&](int i,int rank){
        return lo.f.form(dl[i],L[rank%L.size()]) +
               lo.f.q*hi.f.form(dh[i],H[rank/L.size()]);
    };
    for(int i=0;i<3;i++)for(int j=3;j<=3+i;j++){
        vector<bool> hit(n,false);
        for(int rank=0;rank<n;rank++){
            int z=point(i,rank)+t*point(j,(rank+1)%n);
            assert(!hit[z]);hit[z]=true;
        }
    }
    cout<<"mixed "<<lo.f.q<<" x "<<hi.f.q<<", "<<g<<" groups, "<<n<<" states OK\n";
}
int main(){
    auto data=inputs();
    int states=0;
    for(auto& [q,j]:data)if(q>=17) states+=q*q;
    cout<<"parameters "<<data.size()<<" passed; Q agrees, 67 orders, "
        <<states<<" states, "<<states*6<<" comparisons\n";
    auto p=fast();
    cout<<"table p25.txt checked, same directions as params? "<<(p.dirs==data.at(25).dirs)<<"\n";
    // Negative control: interpret the other 25 permutation literally in
    // the proof's state codes and with the proof's six fast directions.
    set<pair<int,int>> wrong;
    for(int s=0;s<625;s++)
        wrong.emplace(p.f.form(0,s),p.f.form(3,data.at(25).step[s]));
    cout<<"wrong 25 table, distinct fast (0,3) pairs "<<wrong.size()<<" of 625\n";
    assert(wrong.size()<625);
    mixed(data.at(25),data.at(27),26);
    mixed(data.at(27),data.at(25),26);
    mixed(data.at(17),data.at(19),18);
    mixed(data.at(27),data.at(243),28);
    mixed(data.at(81),data.at(81),33);
}
