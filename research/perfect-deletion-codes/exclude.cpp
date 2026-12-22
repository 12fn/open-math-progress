// Independent exhaustive verifier for nonexistence at the lower bounds.
// No input certificates or search code needed. Standard C++17.
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <algorithm>
using Mask=std::uint64_t;
int q;
Mask cell(int a,int b){return Mask(1)<<(q*a+b);}
int count(Mask s){return __builtin_popcountll(s);}
Mask diagonal,incident[8];
std::vector<Mask> choices[64],start;
long long calls;
bool possible(Mask left,int slots){
    ++calls;
    if(slots==0)return left==0;
    int loops=count(left&diagonal);
    if(!left || loops>2*slots || count(left)>10*slots)return false;
    // Each remaining loop costs one extra position over a symbol's support count.
    int positions=loops;
    for(int i=0;i<q;i++){
        int d=count(left&incident[i]);
        // One word may cover six nonloops incident with i if it owns ii.
        // All other words containing i cover at most four apiece.
        if(left&cell(i,i)){++positions;d=std::max(0,d-6);}
        positions+=(d+3)/4;
    }
    if(positions>5*slots)return false;
    Mask candidates=loops?(left&diagonal):left;
    int col=__builtin_ctzll(candidates);
    for(auto c:choices[col])
        if((c&left)==c && possible(left^c,slots-1))return true;
    return false;
}
bool run(int alphabet,int m){
    q=alphabet;
    calls=0;diagonal=0;start.clear();
    for(auto& v:choices)v.clear();
    Mask square=0;
    for(int i=0;i<q;i++){
        diagonal|=cell(i,i);incident[i]=0;
        for(int j=0;j<q;j++){
            square|=cell(i,j);
            if(i!=j)incident[i]|=cell(i,j)|cell(j,i);
        }
    }
    std::set<Mask> all;
    for(int n=0;n<q*q*q*q*q;n++){
        int v=n,w[5];Mask c=0;
        for(int j=0;j<5;j++){
            w[j]=v%q;v/=q;
            for(int i=0;i<j;i++)c|=cell(w[i],w[j]);
        }
        all.insert(c);
    }
    Mask tri=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)tri|=cell(i,j);
    for(auto c:all){
        if((c&diagonal)==(cell(0,0)|cell(1,1)) && !(c&~tri))start.push_back(c);
        for(int j=0;j<q*q;j++)if(c>>j&1)choices[j].push_back(c);
    }
    // m<q forces a word owning two loops. Normalize only this word.
    if(m>=q)return possible(square,m);
    for(auto s:start)if(possible(square^s,m-1))return true;
    return false;
}
int main(){
    int min[]={0,0,0,0,2,3,4,6,7};
    for(int i=4;i<=8;i++){
        if(run(i,min[i]))return 1;
        std::cout<<"excluded "<<i<<" "<<min[i]<<" nodes "<<calls<<std::endl;
        if(i>=7)continue;
        if(!run(i,min[i]+1))return 2;
        std::cout<<"positive control "<<i<<" "<<min[i]+1<<" nodes "<<calls<<std::endl;
    }
}
