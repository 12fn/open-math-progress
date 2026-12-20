// Standalone streaming check of a binary graph labelling. No construction code.
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <set>
#include <vector>
using namespace std;
using Sum=uint64_t;
uint32_t readInt() {
    uint32_t x=0;
    if(!cin.read(reinterpret_cast<char*>(&x),4))throw runtime_error("short stream");
    return x;
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try{
        uint32_t a=readInt(),b=readInt(),m=readInt();
        Sum n=Sum(a)*b;
        if(a<2||a%2||b<3||b%2==0||m<2||n>10000000||n*(2*Sum(m)+1)>350000000)
            throw runtime_error("parameters");
        Sum q=n*(2*Sum(m)+1);
        vector<bool> seen(q+1,false);
        auto label=[&](){
            uint32_t x=readInt();
            if(x==0||x>q||seen[x])throw runtime_error("not a permutation");
            seen[x]=true;return x;
        };
        vector<Sum> u(n),v(n),x(a),column(a);
        for(Sum i=0;i<n;i++)u[i]=v[i]=label();
        for(unsigned j=0;j<m;j++){
            fill(column.begin(),column.end(),0);
            for(auto* side:{&u,&v})for(Sum i=0;i<n;i++){
                unsigned t=label();
                (*side)[i]+=t;column[i/b]+=t;
            }
            if(!j)x=column;
            if(x!=column)throw runtime_error("multiple independent-vertex sums in one copy");
        }
        if(cin.peek()!=char_traits<char>::eof())throw runtime_error("trailing data");
        set<Sum> colors;
        for(Sum i=0;i<n;i++) {
            Sum t=x[i/b];
            if(t==u[i]||t==v[i]||u[i]==v[i])throw runtime_error("adjacent collision");
            colors.insert(t);colors.insert(u[i]);colors.insert(v[i]);
            if(colors.size()!=3)throw runtime_error("more than three colors");
        }
        cout<<a<<' '<<b<<' '<<m<<" verified "<<q<<" edges, sums";
        for(Sum t:colors)cout<<' '<<t;
        cout<<'\n';
    } catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
}
