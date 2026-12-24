// All unlabelled trees with at most 14 vertices, by adding leaves, and h of each of them by complete search.
// Writes optima.tsv: order, code of the tree, parents, h, and a largest pair as two bit masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
using Tree=vector<vector<int>>;
string code(const Tree &g,int v,int p){
    vector<string> pieces;
    for(int w:g[v]) if(w!=p) pieces.push_back(code(g,w,v));
    sort(pieces.begin(),pieces.end());
    string s="(";
    for(auto &t:pieces) s+=t;
    return s+")";
}
string canon(const Tree &g){
    string c=code(g,0,-1);
    for(int i=1;i<(int)g.size();++i) c=min(c,code(g,i,-1));
    return c;
}
using Key=unsigned __int128;
using Entry=pair<Key,int>;
pair<int,int> optimum(const Tree &g){
    int n=g.size();
    int d[14][14];
    for(int i=0;i<n;i++){
        fill(d[i],d[i]+n,99);
        d[i][i]=0;
        for(int j:g[i]) d[i][j]=1;
    }
    for(int k=0;k<n;k++) for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
    Key unit[14][14];
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)
        unit[i][j]=Key(1)<<(5*d[i][j]);
    vector<Key> f(1<<n);
    vector<Entry> bucket[8];
    for(int m=1;m<(1<<n);m++){
        int k=__builtin_popcount(m);
        if(k>n/2) continue;
        int i=__builtin_ctz(m), r=m&(m-1);
        Key h=f[r];
        for(int t=r;t;t&=t-1) h+=unit[i][__builtin_ctz(t)];
        f[m]=h;
        bucket[k].emplace_back(h,m);
    }
    for(int k=n/2;k>=1;k--){
        auto &z=bucket[k];
        sort(z.begin(),z.end());
        for(size_t i=0;i<z.size();i++)
            for(size_t j=i+1;j<z.size() && z[j].first==z[i].first;j++)
                if(!(z[i].second & z[j].second)) return {z[i].second,z[j].second};
    }
    return {0,0};
}
int main(){
    ofstream out("optima.tsv");
    out<<"n\tcode\tparents_of_1_to_n_minus_1\th\tmask_A\tmask_B\n";
    map<string,Tree> level;
    level["()"]=Tree(1);
    int total=0;
    for(int n=1;n<=14;n++){
        map<int,int> counts;
        map<string,Tree> next;
        for(auto &[key,g]:level){
            auto [a,b]=optimum(g);
            int h=__builtin_popcount(a);
            counts[h]++;
            total++;
            out<<n<<'\t'<<key<<'\t';
            for(int i=1;i<n;i++) out<<(i>1?",":"")<<g[i][0];
            out<<'\t'<<h<<'\t'<<a<<'\t'<<b<<'\n';
            if(n==14) continue;
            for(int i=0;i<n;i++){
                Tree t=g;
                t.push_back({i});
                t[i].push_back(n);
                string k=canon(t);
                next.try_emplace(k,move(t));
            }
        }
        cout<<n<<" trees="<<level.size();
        for(auto [k,m]:counts) cout<<" h="<<k<<" count="<<m;
        cout<<'\n';
        level.swap(next);
    }
    cout<<"Total "<<total<<"\n";
    assert(out.good());
}
