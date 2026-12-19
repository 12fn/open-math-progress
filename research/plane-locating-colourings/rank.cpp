// Independent exact verifier of the weighted counting certificates.
// C++17. Reads rows "q k w_1 ... w_k" from standard input.
#include <algorithm>
#include <iostream>
#include <functional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Int = long long;
void require(bool ok){if(!ok) throw runtime_error("invalid certificate");}

Int check(int q, const vector<Int>& w){
    int k=w.size(), n=q*q+q+1, cap=1<<(k-2);
    // f[x] by minimising the second moment for a given union size.
    vector<Int> f(cap+1);
    for(int x=1;x<=cap;x++){
        Int mass=(q+1)*x;
        int b=1;
        while(b<=n){
            Int d=mass/b, r=mass%b;
            if((b-r)*d*d+r*(d+1)*(d+1) <= mass+x*(x-1))break;
            ++b;
        }
        f[x]=b;
    }
    // Process possible part sizes from smallest rank by size to largest.
    // dp[b,s] = minimum for the processed tail, each size <= b, total s.
    const Int inf=1LL<<55;
    vector<Int> dp((cap+1)*(n+1),inf), next(dp);
    for(int b=0;b<=cap;++b)dp[b*(n+1)]=0;
    for(int r=0;r<k;++r){
        vector<Int> list{0};
        for(int j=0;j<k;++j)if(j!=r){
            int len=list.size();
            for(int a=0;a<len;++a)list.push_back(list[a]+w[j]);
        }
        sort(list.begin(),list.end(),greater<Int>());
        Int top=0;
        for(int b=0;b<=cap;++b){
            if(b>0)top+=list[b-1];
            Int charge=f[b]*w[k-1-r]-top;
            int start=b*(n+1);
            for(int s=0;s<=n;++s){
                Int val=b==0?inf:next[start-(n+1)+s];
                if(s>=b && dp[start+s-b]!=inf)
                    val=min(val,dp[start+s-b]+charge);
                next[start+s]=val;
            }
        }
        dp.swap(next);
    }
    return dp.back();
}
int main(){
    try{
        string line;
        int rows=0;
        while(getline(cin,line)){
            istringstream in(line);
            int q,k;
            require(bool(in>>q>>k) && 2<=q && q<=79 && 3<=k && k<=13);
            vector<Int> w(k);
            for(auto& v:w)require(bool(in>>v) && 0<=v && v<=100000);
            string extra;
            require(!(in>>extra) && is_sorted(w.rbegin(),w.rend()));
            Int gap=check(q,w);
            require(gap>0);
            cout<<"q="<<q<<"  lower="<<k+1<<"  gap="<<gap<<endl;
            ++rows;
        }
        require(rows>0);
    }catch(exception& e){cerr<<e.what()<<endl;return 1;}
}
