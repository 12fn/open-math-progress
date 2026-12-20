// Second, certificate-free exhaustive calculation. No changes of row
// order or colour names. No prefix tree. No data from certify.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using Subset = array<int,7>;
using Secret = array<int,7>;
uint64_t binom[82][8];
vector<vector<Secret>> groups[8];
// digit matches as a 4-digit base-8 numeral
int matchvalue[81][3];

void prepare(){
    for(int n=0;n<=81;++n)for(int k=0;k<=7;++k)
        binom[n][k]=k==0?1:n<k?0:binom[n-1][k]+binom[n-1][k-1];
    int c=0;
    for(int a=0;a<3;++a)for(int b=0;b<3;++b)
    for(int d=0;d<3;++d)for(int e=0;e<3;++e){
        for(int i=0;i<3;++i)matchvalue[c][i]=(a==i)*512+(b==i)*64+(d==i)*8+(e==i);
        ++c;
    }
    for(int n=5;n<=7;++n){
        for(int i=0;i<=n;++i)for(int j=i;j<=n;++j){
            Secret s{};
            fill(s.begin()+i,s.begin()+j,1);
            fill(s.begin()+j,s.begin()+n,2);
            vector<Secret> g;
            do { g.push_back(s); } while(next_permutation(s.begin(),s.begin()+n));
            groups[n].push_back(g);
        }
        sort(groups[n].begin(),groups[n].end(),[](auto& a,auto& b){return a.size()>b.size();});
    }
}
template<int N> bool separates(const Subset& s){
    // Tabulate contributions of all 27 assignments at the first three positions.
    // The four counters fit without carry. Restart marks for each composition.
    static uint64_t used[4096], label;
    int first[3][3][3];
    for(int a=0;a<3;++a)for(int b=0;b<3;++b)for(int c=0;c<3;++c)
        first[a][b][c]=matchvalue[s[0]][a]+matchvalue[s[1]][b]+matchvalue[s[2]][c];
    for(auto& group:groups[N]){
        ++label;
        for(auto& t:group){
            int v=first[t[0]][t[1]][t[2]];
            for(int j=3;j<N;++j)v+=matchvalue[s[j]][t[j]];
            if(used[v]==label)return false;
            used[v]=label;
        }
    }
    return true;
}
uint64_t index5(const Subset& a,int skip){
    uint64_t id=0;
    int j=1;
    for(int i=0;i<6;++i)if(i!=skip)id+=binom[a[i]][j++];
    return id;
}
int main(){
    prepare();
    vector<unsigned char> pass(binom[81][5]);
    Subset x{};
    // Enumerate all five-subsets, indexed in colex order.
    for(x[4]=4;x[4]<81;++x[4])
    for(x[3]=3;x[3]<x[4];++x[3])
    for(x[2]=2;x[2]<x[3];++x[2])
    for(x[1]=1;x[1]<x[2];++x[1])
    for(x[0]=0;x[0]<x[1];++x[0])
        pass[index5(x,5)]=separates<5>(x);
    // Enumerate all six-subsets. Check all their five-faces, then all
    // compositions at size six. Extend each survivor by any larger column.
    for(x[5]=5;x[5]<81;++x[5])
    for(x[4]=4;x[4]<x[5];++x[4])
    for(x[3]=3;x[3]<x[4];++x[3])
    for(x[2]=2;x[2]<x[3];++x[2])
    for(x[1]=1;x[1]<x[2];++x[1])
    for(x[0]=0;x[0]<x[1];++x[0]){
        bool possible=true;
        for(int d=5;d>=0;--d)if(!pass[index5(x,d)]){possible=false;break;}
        if(!possible || !separates<6>(x))continue;
        for(x[6]=x[5]+1;x[6]<81;++x[6])if(separates<7>(x)){
            cerr<<"Survivor:";
            for(int col:x)cerr<<' '<<col;
            cerr<<'\n';
            return 1;
        }
    }
    cout<<"No seven-subset separates every composition.\n";
}
