// Discovery and certificate writer. No external libraries.
// Run in a directory with an empty cert/ (overwrites generated files).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;

using Arc = array<int,8>;  // bit masks
const vector<string> profiles = {"33232223","33322223","33332213","33333113","33333203"};
const int inv[] = {0,1,4,5,2,3,6};
int countbits(int x){return __builtin_popcount(x);}
vector<int> digits(int x) {
    vector<int> d;
    for(int i=0;i<7;i++) if((x>>i)&1) d.push_back(i);
    return d;
}
string profile(const Arc &a) {
    string s;
    for(int m:a) s+=char('0'+countbits(m));
    return s;
}
string key(const Arc &a) {
    string s;
    for(int m:a) {
        if(!s.empty()) s+='.';
        for(int i:digits(m)) s+=char('0'+i);
    }
    return s;
}
using Word = uint64_t;
Word lines[8][128];
vector<Arc> catalog;
void arcs(int j, Arc &a, const array<vector<int>,8> &opts, Word l1,Word l2,Word l3,Word l4) {
    if(j==7){catalog.push_back(a);return;}
    for(int m:opts[j]){
        Word z=lines[j][m];
        if(z&l4) continue;
        a[j]=m;
        arcs(j+1,a,opts,l1|z,l2|(z&l1),l3|(z&l2),l4|(z&l3));
    }
}
void enumerate(){
    for(int t=0;t<8;++t) for(int m=0;m<128;++m)
        for(int u=0;u<7;++u) for(int v=0;v<7;++v)
            if(m>>(t==7?v:(u+t*v)%7)&1) lines[t][m]|=Word(1)<<(u*7+v);
    for(auto p:profiles){
        array<vector<int>,8> opts;
        for(int j=0;j<8;j++) for(int m=0;m<128;m++)
            if(countbits(m)==p[j]-'0') opts[j].push_back(m);
        size_t first=catalog.size();
        Arc a{};
        for(int u:opts[0]) if((u&3)==3) for(int v:opts[7]) if(v&1){
            a[0]=u;a[7]=v;
            Word x=lines[0][u], y=lines[7][v];
            arcs(1,a,opts,x|y,x&y,0,0);
        }
        sort(catalog.begin()+first,catalog.end());
        cerr<<p<<" "<<catalog.size()-first<<" arcs\n";
    }
}
struct V{
    int x,y,z;
    int operator*(V b)const{return (x*b.x+y*b.y+z*b.z)%7;}
    V operator+(V b)const{return {(x+b.x)%7,(y+b.y)%7,(z+b.z)%7};}
    V operator*(int a)const{return {x*a%7,y*a%7,z*a%7};}
    V cross(V b)const{return {(49+y*b.z-z*b.y)%7,(49+z*b.x-x*b.z)%7,(49+x*b.y-y*b.x)%7};}
    string str()const{return to_string(x*100+y*10+z+1000).substr(1);}
};
map<Arc,pair<int,string>> cover;
vector<Arc> roots;
void orbit(const Arc &seed,int id) {
    vector<V> s={{0,0,1}};
    for(int t=0;t<8;t++) for(int h:digits(seed[t]))
        s.push_back(t==7?V{0,1,h}:V{1,t,h});
    for(V o:s){
        vector<V> axes;
        for(V p:s){
            V d=o.cross(p);
            if(count_if(s.begin(),s.end(),[&](V x){return (d*x)==0;})==4) axes.push_back(p);
        }
        // p goes to (1,0,0), q to (0,1,0), o to (0,0,1).
        for(V p:axes) for(V q:axes){
            V u=q.cross(o),v=o.cross(p),w=p.cross(q);
            if(!(u*p)) continue;
            for(int r=1;r<=6;r++) {
                V rv=v*r;
                Arc m{};
                for(V b:s) {
                    int x=u*b, y=rv*b, z=w*b;
                    if(x) m[y*inv[x]%7]|=1<<(z*inv[x]%7);
                    else if(y) m[7]|=1<<(z*inv[y]%7);
                }
                if(find(profiles.begin(),profiles.end(),profile(m))==profiles.end())continue;
                for(int i:digits(m[0])) if(i){
                    Arc dest{};
                    for(int t=0;t<8;t++) for(int j:digits(m[t]))
                        dest[t]|=1<<(j*inv[i]%7);
                    cover.emplace(dest,make_pair(id,u.str()+rv.str()+(w*inv[i]).str()));
                }
            }
        }
    }
}
void compress(){
    for(auto &a:catalog) if(!cover.count(a)){
        orbit(a,roots.size());
        roots.push_back(a);
        assert(cover.count(a));
    }
    cerr<<roots.size()<<" roots, "<<cover.size()<<" covered\n";
    assert(cover.size()==catalog.size());
    ofstream out("cert/cover");
    out<<roots.size()<<" "<<catalog.size()<<"\n";
    for(auto &a:roots) out<<key(a)<<"\n";
    for(auto &a:catalog){
        auto [id,mat]=cover.at(a);
        out<<key(a)<<" "<<id<<" "<<mat<<"\n";
    }
    out.close(); assert(out);
}

// Each of the 49 planes per slope has its own bit position.
// Each group contributes 0,1 or 2 to each plane after removing collinear triples.
struct Choice{Word lo[6],hi[6];};
struct Counts{Word o[6],t[6],f[6];};
Choice options[8][6];
int len[8],orderG[8];
int worst;
void solve(int level,const Counts &z,int cap){
    if(level==8) {worst=cap;return;}
    int g=orderG[level];
    Counts child;
    for(int j=0;j<len[g] && worst<cap;++j) {
        auto &d=options[g][j];
        int m=0;
        for(;m<cap-1;m++){
            Word carry=z.o[m]&d.lo[m];
            Word two=z.t[m]^d.hi[m];
            Word four=(z.t[m]&d.hi[m])|(carry&two);
            child.o[m]=z.o[m]^d.lo[m];
            child.t[m]=two^carry;
            child.f[m]=z.f[m]^four;
            if((z.f[m]&four)|(child.f[m]&child.t[m]))break;
        }
        if(m+1>worst) solve(level+1,child,m+1);
    }
}
int obstruction(const Arc &base,const Arc &partner){
    for(int t=0;t<8;++t) {
        vector<int> y=digits(base[t]), x=digits(partner[t]);
        assert(x.size()==y.size());
        len[t]=0;orderG[t]=t;
        do {
            if(t==0&&(x[0]!=0||x[1]!=1))continue;
            if(t==7&&x[0]!=0)continue;
            Choice d{};
            bool bad=false;
            for(int k=0;k<6;++k){
                for(size_t i=0;i<x.size();++i) {
                    Word z=lines[t][1<<((x[i]+(6-k)*y[i])%7)];
                    if(d.hi[k]&z) {bad=true;break;}
                    d.hi[k]|=d.lo[k]&z;
                    d.lo[k]^=z;
                }
                if(bad)break;
            }
            if(!bad) options[t][len[t]++]=d;
        }while(next_permutation(x.begin(),x.end()));
        if(!len[t])return 0;
    }
    sort(orderG,orderG+8,[&](int a,int b){
        return make_pair(len[a],-countbits(base[a]))<make_pair(len[b],-countbits(base[b]));
    });
    worst=0;
    solve(0,Counts{},7);
    if(worst==7){cerr<<"possible lift "<<key(base)<<" "<<key(partner)<<"\n";exit(2);}
    return worst;
}
int main(){
    enumerate();
    compress();
    ofstream proof("cert/lift");
    int id=0;
    for(auto &a:roots) {
        string p=profile(a);
        array<int,7> hist{};
        for(auto &b:catalog) if(profile(b)==p){
            int k=obstruction(a,b);
            proof<<k;
            hist[k]++;
        }
        proof<<"\n";
        cerr<<"root "<<id++<<" "<<p<<" ";
        for(int f:hist)cerr<<f<<" ";
        cerr<<double(clock())/CLOCKS_PER_SEC<<"s\n";
    }
    proof.close();assert(proof);
}
