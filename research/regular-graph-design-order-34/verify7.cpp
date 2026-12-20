// Independent checker for the order-28, girth-at-least-seven exclusion.
#include <array>
#include <algorithm>
#include <bit>
#include <iostream>
#include <fstream>
#include <vector>
#include <stdexcept>
#include <cstdint>
using namespace std;
using U=uint32_t;
using Graph=array<U,28>;
constexpr U one(int i) {return U(1)<<i;}
constexpr U all=one(28)-1;
void require(bool b,const char* s) { if (!b) throw runtime_error(s); }

// Count completions of the rooted tree with all labels fixed, including
// the six remaining labels. Unused outside labels are interchangeable.
Graph h;
U viable(int i) {
    // An edge can be added only at distance >= 6.
    U balls=one(i);
    for(int r=0;r<5;r++) {
        U next=balls;
        for(U k=balls;k;k&=k-1)next|=h[countr_zero(k)];
        balls=next;
    }
    return all^balls;
}
long long complete(int x, int freeAt, U open, int start) {
    if(!open)return 1;
    if(!(open&one(x))) { x=countr_zero(open); start=x+1; }
    if(x>=freeAt)return 0; // a separate component on at most six vertices
    int left=3-popcount(h[x]);
    U candidates=open&viable(x)&~(one(start)-1);
    if(popcount(candidates)<left)return 0;
    long long ans=0;
    U old=candidates&(one(freeAt)-1);
    while(old){
        int y=countr_zero(old);
        h[x]|=one(y); h[y]|=one(x);
        U smaller=open;
        if(left==1)smaller^=one(x);
        if(popcount(h[y])==3)smaller^=one(y);
        ans+=complete(x,freeAt,smaller,y+1);
        h[x]^=one(y); h[y]^=one(x);
        old&=old-1;
    }
    // Finish this row entirely with fresh neighbours.
    if(freeAt+left<=28) {
        int choices=1;
        for(int t=0;t<left;t++) {
            h[x]|=one(freeAt+t); h[freeAt+t]=one(x);
            choices=choices*(28-freeAt-t)/(t+1);
        }
        ans+=choices*complete(x,freeAt+left,open^one(x),0);
        for(int t=0;t<left;t++) {
            h[x]^=one(freeAt+t); h[freeAt+t]=0;
        }
    }
    return ans;
}
long long census(){
    int end=1;
    for(int i=0;i<10;i++)for(int j=0;j<(i==0?3:2);j++) {
        h[i]|=one(end);h[end++]=one(i);
    }
    return complete(10,22,all^(one(10)-1),11);
}

// The first graph is in certificate order. Map its vertices successively
// to unused vertices of the second graph.
int image[28];
int maps(const Graph& a,const Graph& b,int next,U freeSet) {
    if(next==28)return 1;
    U adj=0,choices=freeSet;
    for(U s=a[next]&(one(next)-1);s;s&=s-1) {
        int j=image[countr_zero(s)];
        adj|=one(j);choices&=b[j];
    }
    int total=0;
    for(;choices;choices&=choices-1) {
        int v=countr_zero(choices);
        if((b[v]&~freeSet)!=adj)continue;
        image[next]=v;
        total+=maps(a,b,next+1,freeSet^one(v));
    }
    return total;
}

void validate(const Graph& a){
    for(U x:a)require(x<=all,"out of range");
    for(int i=0;i<28;i++) {
        require(a[i]<one(28) && !(a[i]&one(i)) && popcount(a[i])==3,"not cubic");
        U ball=one(i), frontier=ball;
        for(int t=0;t<3;t++){
            U next=0;
            for(U s=frontier;s;s&=s-1)next|=a[countr_zero(s)];
            frontier=next&~ball;
            ball|=frontier;
        }
        require(popcount(ball)==22,"short cycle");
        for(int j=0;j<28;j++) require(bool(a[i]&one(j))==bool(a[j]&one(i)),"asymmetry");
    }
}

#include "cover.hpp"
int main(int argc,char **argv) try {
    require(argc==2,"supply representatives");
    ifstream in(argv[1]);
    require(in.good(),"input missing");
    vector<Graph> reps;
    long long sum=0;
    Graph a;
    while(in>>ws && in.peek()!=EOF) {
        for(U &x:a)require(bool(in>>x),"bad adjacency array");
        validate(a);
        for(const Graph &b:reps)require(!maps(a,b,0,all),"isomorphic entries");
        int aut=maps(a,a,0,all);
        require(aut>0 && (28LL*6*512*720)%aut==0,"bad group order");
        sum+=28LL*6*512*720/aut;
        reps.push_back(a);
        cout<<reps.size()<<" aut "<<aut<<" subtotal "<<sum<<endl;
    }
    long long full=census();
    cout<<"direct count "<<full<<endl;
    require(full==sum,"list incomplete");
    for (const Graph &g:reps)exclude(g);
    cout<<"OK"<<endl;
} catch (const exception& e) {
    cerr<<"REJECT: "<<e.what()<<endl;
    return 1;
}
