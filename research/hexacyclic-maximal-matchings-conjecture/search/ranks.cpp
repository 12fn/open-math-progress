// Additional evidence only. Enumerate all words, keeping the first few levels.
#include "engine.hpp"
#include <map>
#include <vector>
#include <fstream>
int main(){
    init();
    if(!cin) return 1;
    ofstream out("certificates/ranks.txt");
    for(int h=5;h<=13;h++){
        map<long long,vector<string>> lo,hi;
        scan("ABC",h,[&](string w,M m){
            auto v=m.tr();
            if(lo.size()<8 || v<=lo.rbegin()->first){
                lo[v].push_back(w);
                if(lo.size()>8) lo.erase(prev(lo.end()));
            }
            if(hi.size()<8 || v>=hi.begin()->first){
                hi[v].push_back(w);
                if(hi.size()>8) hi.erase(hi.begin());
            }
        });
        auto write=[&](const auto& p){
            out<<h<<" "<<p.first;
            for(auto &x:p.second) out<<" "<<x;
            out<<"\n";
        };
        for(auto &p:lo)write(p);
        for(auto it=hi.rbegin();it!=hi.rend();++it)write(*it);
    }
}
