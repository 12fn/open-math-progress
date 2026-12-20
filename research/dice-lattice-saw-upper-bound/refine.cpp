// Exploratory adaptive memory selection. Only output passed through check.py is trusted.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
int low(U x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}
struct Hash {
 size_t operator()(U x) const {
    L a= L(x) ^ L(x>>64)*0x9e3779b97f4a7c15ULL;
    a^=a>>30; a*=0xbf58476d1ce4e5b9ULL; a^=a>>27;
    return a;
 }
};
using P=pair<int,int>;
P rot(P a){return {-a.second,a.first+a.second};}
P reflect(P a){return {a.first+a.second,-a.second};}
constexpr int options[]={0,1,2,3,5,8,9,10,11};
constexpr U base=8;
U dest[12][128];
void maps(){
 vector<P> p;
 for(int r=1;r<=6;r++)for(int d=0;d<6;d++)for(int q=0;q<r;q++){
    P a={r-q,q};for(int i=0;i<d;i++)a=rot(a);
    p.push_back(a);
 }
 for(int i:options)for(int j=0;j<int(p.size());j++){
    auto a=p[j];for(int k=i/2;k<6;k++)a=rot(a);--a.first;
    if(i%2)a=reflect(a);
    auto iter=find(p.begin(),p.end(),a);
    if(iter!=p.end())dest[i][j]=U(1)<<(iter-p.begin());
 }
}
U child(U m,int d){
    if((m>>(d/2))&1)return 0;
    U b=base;
    for(;m;m&=m-1)b|=dest[d][low(m)];
    return b;
}
// Index sets by their ordered lists of occupied positions.
struct Prefix {
    int pos=-1, first=0, next=0, value=0;
};
struct Trie {
    vector<Prefix> nodes{{}};
    void add(U a,int id){
        int k=0;
        for(;a;a&=a-1){
            int p=low(a), j=nodes[k].first;
            while(j&&nodes[j].pos!=p)j=nodes[j].next;
            if(!j){
                j=nodes.size();
                nodes.push_back(Prefix{p,0,nodes[k].first,0});
                nodes[k].first=j;
            }
            k=j;
        }
        nodes[k].value=id;
    }
    void subsets(U a,int k,vector<int>& output)const{
        if(nodes[k].value)output.push_back(nodes[k].value);
        for(int j=nodes[k].first;j;j=nodes[j].next)
            if((a>>nodes[j].pos)&1)subsets(a,j,output);
    }
};
struct Link{int first,len;};
using Row=array<int,9>;

void refine(vector<U>& memory,int goal,const char* path){
    vector<Row> A(memory.size());
    vector<Link> refs{{0,0}};
    vector<int> choices;
    int N=memory.size()-1;
    {
        Trie trie;
        for(int i=1;i<=N;i++)trie.add(memory[i],i);
        unordered_map<U,int,Hash> id;
        id[0]=0;
        for(int i=1;i<=N;i++)for(int k=0;k<9;k++){
            U a=child(memory[i],options[k]);
            auto [it,fresh]=id.emplace(a,id.size());
            if(fresh){
                int start=choices.size();
                trie.subsets(a,0,choices);
                refs.push_back({start,int(choices.size())-start});
            }
            A[i][k]=it->second;
        }
    }
    cerr<<N<<" expanded, "<<refs.size()<<" queries, "<<choices.size()<<" alternatives"<<endl;
    vector<Row>B(N+1);
    vector<int> active,keep(N+1,1),best(refs.size()),second(refs.size());
    for(int i=1;i<=N;i++)active.push_back(i);
    vector<double> v(N+1,1),w=v,u=v,h=v;
    w[0]=v[0]=0;
    for(int r=0;;r++){
        auto improve=[&](){
            for(size_t i=1;i<refs.size();i++){
                int x=0,y=0; auto [a,len]=refs[i];
                for(int j=a;j<a+len;j++){
                    int z=choices[j]; if(!keep[z])continue;
                    if(x==0||v[z]<v[x])y=x,x=z;
                    else if(y==0||v[z]<v[y])y=z;
                }
                best[i]=x; second[i]=y;
            }
            for(int i:active)for(int k=0;k<9;k++)B[i][k]=best[A[i][k]];
        };
        double hi=0;
        for(int step=0;step<56;step++){
            if((r==0&&step<6)||step==0||step==9||step==23||step==39)improve();
            hi=0;
            for(int i:active){
                double s=0;for(int j:B[i])s+=v[j];
                hi=max(hi,s/v[i]);w[i]=max(s,1.e-22);
            }
            double den=w[1];for(int i:active)w[i]/=den;
            swap(v,w);
        }
        if(int(active.size())<=goal){
            cerr<<active.size()<<" retained; upper estimate "<<setprecision(14)<<sqrt(hi)<<endl;
            vector<int> ids(N+1);
            int t=0;
            for(int i:active)ids[i]=++t;
            ofstream out(path);
            for(int i:active){
                U m=memory[i];out<<"0x"<<hex;
                if(m>>64)out<<L(m>>64)<<setw(16)<<setfill('0');
                out<<L(m)<<dec<<" "<<max(1LL,llround(v[i]*1.e12));
                for(int j:B[i])out<<" "<<ids[j];
                out<<'\n';
            }
            vector<U> res{0};for(int i:active)res.push_back(memory[i]);
            memory=move(res);
            return;
        }
        fill(u.begin(),u.end(),0);u[1]=1;
        for(int step=0;step<45;step++){
            for(int i:active)h[i]=0;
            for(int i:active)for(int s:B[i])h[s]+=u[i]/7.8;
            h[1]+=.00001;
            swap(u,h);
        }
        fill(h.begin(),h.end(),0);
        for(int i:active)for(int c:A[i])if(best[c]>1)
            h[best[c]]+=u[i]*max(0.,v[second[c]]-v[best[c]]);
        vector<pair<double,int>> ranked;
        for(int i:active)if(i>1)ranked.emplace_back(h[i],i);
        sort(ranked.begin(),ranked.end());
        int remove=min(int(active.size())-goal,max(1,int(active.size()*.18)));
        for(int j=0;j<remove;j++)keep[ranked[j].second]=0;
        active.erase(remove_if(active.begin(),active.end(),[&](int i){return !keep[i];}),active.end());
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    maps();
    int goal=stoi(argv[1]),rounds=stoi(argv[2]);
    vector<U> mem{0,base};
    for(int r=0;r<rounds;r++){
        unordered_map<U,int,Hash> used;
        int n=mem.size();
        for(U m:mem)used.emplace(m,1);
        for(int i=1;i<n;i++)for(int d:options){
            U a=child(mem[i],d);
            if(used.emplace(a,1).second)mem.push_back(a);
        }
        if(int(mem.size())>goal)refine(mem,goal,argv[3]);
    }
}
