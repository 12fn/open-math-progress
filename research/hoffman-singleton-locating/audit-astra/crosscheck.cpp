// Additional checks on the split, including recomputation of the multiset filter.
#include "catalog.hpp"
#include "profiles.hpp"
uint64_t countInd(Set remaining){
    if(!remaining)return 1;
    int v=63-__builtin_clzll(remaining);
    Set smaller=remaining-bit(v);
    return countInd(smaller)+countInd(smaller&~adj[v]);
}
// Independent threshold form. Each entry is the best discount bound for
// a class of size n with j columns priced at 1 and k columns priced at 2.
int price[16][6][6];
void prices(){
    for(int j=0;j<=5;j++)for(int k=0;j+k<=5;k++){
        for(int t=0;t<=10;t++){
            int discount=0;
            for(int mask=0;mask<32;mask++){
                int cost=0;
                for(int b=0;b<5;b++)if(mask&(1<<b))cost+=b<j?1:b<j+k?2:0;
                discount+=max(0,t-cost);
            }
            for(int n=1;n<=15;n++)price[n][j][k]=max(price[n][j][k],t*n-discount);
        }
    }
}
int binary=0;
vector<Six> reference;
void tryProfile(Six p){
    for(int mode:{1,2}){
        // Both subsets use a six-bit mask. They cannot overlap.
        for(int two=0;two<(mode==1?1:64);two++){
            if(mode==2 && two==0)continue;
            for(int one=63^two;one>0;one=(one-1)&(63^two)){
                int j=sizeOf(one),k=sizeOf(two),balance=0;
                for(int i=0;i<6;i++){
                    int a=(one>>i)&1,b=(two>>i)&1;
                    auto h=types[p[i]];
                    balance+=h.m*(a+2*b)-price[h.n][j-a][k-b];
                }
                if(balance<0)return;
            }
        }
        if(mode==1)binary++;
    }
    reference.push_back(p);
}
void candidates(Six& p,int depth,int start,int left){
    if(depth==6){
        if(!left)tryProfile(p);
        return;
    }
    if(left<6-depth || left>15*(6-depth))return;
    for(int i=start;i<int(types.size());i++){
        p[depth]=i;
        candidates(p,depth+1,i,left-types[i].n);
    }
}
int main(){
    graph();grow(0,all,0);setup();
    uint64_t count=0;
    for(auto [n,m,list]:types){
        vector<Set> check;
        for(auto [c,x]:*list){
            assert(c && (c&all)==c && sizeOf(c)==n && sizeOf(x)==m);
            Set missing=0;
            for(int i=0;i<50;i++){
                if(c&bit(i))assert(!(adj[i]&c));
                else if(!(c&adj[i]))missing|=bit(i);
            }
            assert(missing==x);
            check.push_back(c);
        }
        sort(check.begin(),check.end());
        assert(adjacent_find(check.begin(),check.end())==check.end());
        count+=check.size();
    }
    assert(countInd(all)==count+1);
    cout<<"Catalogue contents, uniqueness and recursive count agree on "<<count<<" sets"<<endl;
    prices();Six p{};candidates(p,0,0,50);
    sort(allowed.begin(),allowed.end());
    assert(reference==allowed);
    cout<<"Threshold recomputation, binary weights "<<binary<<", ternary "<<reference.size()<<". Identical retained list."<<endl;
}
