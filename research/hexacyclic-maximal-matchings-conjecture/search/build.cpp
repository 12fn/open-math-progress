// g++ -std=c++17 -O2 search/build.cpp -o search/build
// Reads four matrices in A,B,C,P order from the path recurrence.
#include "engine.hpp"
#include <fstream>
#include <map>
#include <vector>
int main() {
    init();
    if (!cin) return 1;
    ofstream small("certificates/short.txt"), local("certificates/local.txt");
    for(int h=5;h<=10;h++){
        map<long long,vector<string>> grouped;
        scan("ABC",h,[&](string w,M x){grouped[x.tr()].push_back(w);});
        for(auto t:{grouped.begin(), next(grouped.begin()),prev(grouped.end(),2),prev(grouped.end())}){
            small<<h<<" "<<t->first;
            for(auto &w:t->second)small<<" "<<w;
            small<<"\n";
        }
    }
    auto compare=[&](string p,string q,int k,int l,int flag=0){
        string alphabet=(p[0]=='D'?"BD":"ABC");
        long long low=1LL<<60, size=0;
        string left,right;
        scan(alphabet,k,[&](string u,M x){
            scan(alphabet,l,[&](string v,M z){
                if(flag==1 && (u.back()!='A'||v.front()!='A'))return;
                if(flag==2 && (u.back()=='A'||u[k-2]=='A'||v.front()=='A'))return;
                if(flag==3 && (u.back()!='B'||v.front()!='B'))return;
                ++size;
                auto d=(x*(mat(p)-mat(q))*z).lo();
                if(d<low){low=d;left=u;right=v;}
            });
        });
        local<<p<<" "<<q<<" "<<size<<" "<<low<<" "<<left<<" "<<right<<"\n";
    };
    compare("AA","BB",3,3);
    compare("AA","BC",3,4);
    compare("A","B",3,3,1);
    compare("ABA","BBB",4,4);
    compare("AB","BB",4,5,2);
    compare("DD","BB",4,5);
    compare("D","B",4,5,3);
}
