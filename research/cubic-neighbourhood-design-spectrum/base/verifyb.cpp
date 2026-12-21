// Independent verification for bipartite residue covers.
// We reuse only the standalone girth-seven checker's dense cover solver.
#include <array>
#include <algorithm>
#include <bit>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <stdexcept>
#include <cstdint>
using namespace std;
#include "censusb.hpp"
using U=uint32_t;
using Graph=array<U,28>;
constexpr U one(int i){return U(1)<<i;}
constexpr U all=one(28)-1;
void require(bool b,const char *s){if(!b)throw runtime_error(s);}
#include "cover.hpp"

struct Type {
    Graph adj;
    array<int,28> walk;
    int order[28],components;
    Type(Graph a):adj(a) {
        components=0;
        U left=all; int k=0;
        while(left){
            U layer=one(countr_zero(left));
            components++;
            while(layer){
                U next=0;
                left^=layer;
                for(U r=layer;r;r&=r-1){
                    int i=countr_zero(r);
                    order[k++]=i;
                    next|=a[i];
                }
                layer=next&left;
            }
        }
        for(int i=0;i<28;i++){
            array<int,28> m{};
            m[i]=1;
            for(int j=0;j<8;j++){
                auto s=m; m.fill(0);
                for(int x=0;x<28;x++) for(U r=a[x];r;r&=r-1)
                    m[x]+=s[countr_zero(r)];
                if(j==5)walk[i]=10000*m[i];
            }
            walk[i]+=m[i];
        }
    }
    int image[28]={};
    Count isomorphisms(const Type& to,int step=0,U todo=all,U pool=all){
        if(!todo)return 1;
        int x=order[step];
        U choices=pool,forced=0;
        for(U s=adj[x]&~todo;s;s&=s-1){
            int i=image[countr_zero(s)];
            choices&=to.adj[i];
            forced|=one(i);
        }
        Count count=0;
        for(;choices;choices&=choices-1) {
            int y=countr_zero(choices);
            if(walk[x]!=to.walk[y] || (to.adj[y]&~pool)!=forced) continue;
            image[x]=y;
            count+=isomorphisms(to,step+1,todo^one(x),pool^one(y));
        }
        return count;
    }
};
void checkPrices(const Graph& a) {
    int w[28][28]={};
    long long total=0;
    int n=0;
    for(int i=0;i<28;i++) for(int j=0;j<i;j++)
        if(!(a[i]&one(j)) && !(a[i]&a[j])){
            int k;
            require((cin>>k)&&k>=-1000000000&&k<=1000000000,"bad price");
            w[i][j]=k;total+=k;n++;
        }
    require(n==252,"wrong size");
    U larger[28];
    for(int i=0;i<28;i++){
        larger[i]=all^(one(i+1)-1);
        for(U r=a[i];r;r&=r-1)larger[i]&=~a[countr_zero(r)];
        larger[i]&=~a[i];
    }
    for(int i=0;i<28;i++)for(U t=larger[i];t;t&=t-1){
        int j=countr_zero(t);
        for(U q=t&larger[j];q;q&=q-1){
            int k=countr_zero(q);
            for(U r=q&larger[k];r;r&=r-1){
                int l=countr_zero(r);
                long long s=0LL+w[j][i]+w[k][i]+w[k][j]+w[l][i]+w[l][j]+w[l][k];
                require(42*s<total,"prices do not separate");
            }
        }
    }
}
int main(int argc,char **argv) try {
    require(argc==2,"supply incidence table file and stream prices on stdin");
    ifstream in(argv[1]);
    require(in.good(),"missing table file");
    map<array<int,28>,vector<Type>> classes;
    Count subtotal=0;
    int n=0;
    vector<Graph> hard;
    while(in>>ws && in.peek()!=EOF){
        Graph a{};
        for(int i=0;i<14;i++) {
            U b;
            require((in>>b) && b<one(14) && popcount(b)==3,"invalid row");
            a[i]=b<<14;
            for(int j=0;j<i;j++)require(popcount(a[i]&a[j])<=1,"four-cycle");
            for(U t=a[i];t;t&=t-1)a[countr_zero(t)]|=one(i);
        }
        for(U r:a)require(popcount(r)==3,"degree");
        Type s(a);
        auto key=s.walk;
        sort(key.begin(),key.end());
        auto &bucket=classes[key];
        for(auto &t:bucket)require(!s.isomorphisms(t),"duplicate graph");
        Count aut=s.isomorphisms(s);
        Count numerator=(1ULL<<s.components)*87178291200ULL; // 14!
        require(aut>0 && numerator%aut==0,"group order");
        subtotal+=numerator/aut;
        bucket.push_back(s);
        int count;
        require((cin>>count) && (count==0||count==252),"price record");
        if(count==0) hard.push_back(a); else checkPrices(a);
        n++;
    }
    string extra;
    require(!(cin>>extra),"extra prices");
    cout<<n<<" graph types, weighted total "<<subtotal<<", direct covers to check "<<hard.size()<<endl;
    Count independent=triples(0,1,1,3,0);
    cout<<"labelled triple count "<<independent<<endl;
    require(subtotal==independent,"incomplete census");
    for(auto &a:hard)exclude(a);
    cout<<"OK"<<endl;
} catch(const exception &e){
    cerr<<"REJECT: "<<e.what()<<endl;return 1;
}
