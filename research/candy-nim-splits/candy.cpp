// Exact winner's take, two plies at a time. Positions fit in 10 six-bit digits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int,10>;
using Key=uint64_t;
unordered_map<Key,int> tab{{0,0}};
Key key(P p){
    sort(p.begin(),p.end());
    Key u=0;
    for(int x:p) u=u*64+x;
    return u;
}
int winner(P s,int nim);
int response(P s,int nim){
    int best=-1;
    for(int i=0;i<10;i++) if((s[i]^nim)<s[i]){
        int x=s[i]; s[i]^=nim;
        best=max(best,x-s[i]+winner(s,0));
        s[i]=x;
    }
    assert(best>=0);
    return best;
}
int winner(P s,int nim){
    if(nim) return response(s,nim);
    Key u=key(s);
    auto it=tab.find(u);
    if(it!=tab.end()) return it->second;
    int best=1000;
    for(int i=0;i<10;i++){
        int x=s[i];
        for(int y=0;y<x;y++){
            s[i]=y;
            best=min(best,response(s,x^y));
        }
        s[i]=x;
    }
    tab[u]=best;
    return best;
}
void parts(int n,int prev,P p,int i,vector<P>& out){
    if(!n){if(i>=4) out.push_back(p);return;}
    for(int x=n;x>prev;x=(x-1)&n){
        p[i]=x;
        parts(n^x,x,p,i+1,out);
    }
}
int main(int argc,char **argv){
    int cap=argc==1?63:stoi(argv[1]);
    assert(3<=cap && cap<=63);
    ofstream f("games.csv");
    f<<"a,b,c,xor,V,splits,bestV,bestSplit,worse,equal,better\n";
    for(int a=0;a<=cap-2;a++){
        vector<P> splits;
        parts(a,0,{},2,splits);
        for(int b=a+1;b<cap;b++)for(int c=b+1;c<=cap;c++){
            int x=a^b^c,n=a+b+c,v=n-2*winner(P{a,b,c},x);
            f<<a<<','<<b<<','<<c<<','<<x<<','<<v<<','<<splits.size()<<',';
            int w=-1000,lt=0,eq=0,gt=0;
            P opt{};
            for(P p:splits){
                p[0]=b;p[1]=c;
                int val=n-2*winner(p,x);
                if(val>w) { w=val; opt=p; }
                lt+=val<v;eq+=val==v;gt+=val>v;
            }
            if(splits.size()){
                f<<w<<',';
                for(int i=2;opt[i];i++) f<<(i==2?"":"+")<<opt[i];
            }else f<<',';
            f<<','<<lt<<','<<eq<<','<<gt<<'\n';
        }
    }
    // Emit all P subgames, in dependency order. Each row is total, W, piles.
    vector<pair<int,Key>> order;
    for(auto [code,w]:tab){
        int n=0;
        for(Key u=code;u;u>>=6) n+=u&63;
        order.emplace_back(n,code);
    }
    sort(order.begin(),order.end());
    ofstream cert("positions.txt");
    for(auto [n,u]:order){
        cert<<n<<" "<<tab.at(u);
        for(;u;u>>=6) cert<<" "<<(u&63);
        cert<<'\n';
    }
    cout<<"max pile "<<cap<<", zero-XOR entries including empty "<<tab.size()<<'\n';
}
