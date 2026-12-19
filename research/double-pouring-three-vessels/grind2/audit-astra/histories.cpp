// Expand coefficient triples by choosing labels, updating and sorting;
// only the normalized endpoint matters for the next generation.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <map>
#include <numeric>
#include <iostream>
#include <vector>
using namespace std;
using Key=array<int,3>;
using Pair=pair<int,int>;
map<Key,pair<long long,int>> hist[14];
long long occ[131072];
vector<uint32_t> store;
void descend(int depth, int middle,int width) {
    int height=2<<depth;
    if(depth<=13) store.push_back((width<<15)+middle);
    // Prescribe the last update and test all endpoint permutations
    // that could yield a positive large v. For other ranks v <= width.
    for(int cx:{0,middle}){
        int cy=width,cz=middle-cx;
        int v=(2*cy-cx)-cz;
        if(v>height&&v%2)occ[v]++;
    }
    if(depth==15)return;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        Key a={0,middle,width};
        a[i]+=a[i]-a[j];
        sort(a.begin(),a.end());
        int w=a[2]-a[0], x=a[1]-a[0];
        if(w>height && ((w|x)&1)){
            assert(0<x&&x<w);
            descend(depth+1,x,w);
        }
    }
}
int main(){
    descend(0,1,2);
    sort(store.begin(),store.end());
    // Depth is determined by 2^d < W <= 2^(d+1).
    for(size_t l=0,r;l<store.size();l=r){
        r=l+1;while(r<store.size()&&store[l]==store[r])++r;
        int w=store[l]>>15,x=store[l]&32767;
        int d=0;while((2<<d)<w)++d;
        assert(d<=13&&gcd(x,w)==1&&r-l<100000000);
        auto &cell=hist[d][{(x*60)>>d,(w*60)>>d,(x&1)+2*(w&1)}];
        cell.first+=r-l;cell.second=max(cell.second,int(r-l));
    }
    for(int d=0;d<=13;d++)
      for(auto [coord,values]:hist[d]){
        auto [x,w,p]=coord;cout<<"h "<<d<<" "<<x<<" "<<w<<" "<<p<<" "<<values.first<<" "<<values.second<<"\n";
      }
    for(int t=3;t<=16;t++)
      for(int p=(1<<t)+1;p<(2<<t);p+=2)cout<<"p "<<t<<" "<<p<<" "<<occ[p]<<"\n";
    cerr<<"histories through depth 13 "<<store.size()<<endl;
}
