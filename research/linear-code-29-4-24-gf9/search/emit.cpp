// Find a completion or emit the final-row masks. Points use global bit indices.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using U=uint64_t;
int n,r;
U G[10],L[55][10];
int wt(U x){return __builtin_popcountll(x);}
void visit(int t, int need, U sel, U av){
    if (t==r-1){
        if (need<=min(4,wt(av))) {cerr<<"completion\n"; exit(1);}
        unsigned code=0,bit=1;
        for(U g=G[t];g;g&=g-1,bit*=2)
            if((g&-g)&av)code+=bit;
        const char *d="0123456789abcdef";
        cout<<d[code/16]<<d[code%16];
        return;
    }
    int b=0;
    for(int i=t;i<r;i++) b+=min(4,wt(av&G[i]));
    if (b<need) return;
    U row=av&G[t];av^=row;
    int lo=need-b+min(4,wt(row));
    for(U m=row;;m=(m-1)&row){
        int w=wt(m);
        if(w>=lo && w<=4){
            U a=av;
            // Only a line meeting the new row once can newly block a future point.
            if(t>=3) for(U y=m;y;y&=y-1)
                for(U l:L[__builtin_ctzll(y)]) if(wt(sel&l)==3) a&=~l;
            visit(t+1,need-w,sel|m,a);
        }
        if(!m)break;
    }
}
int main(){
    cin>>n>>r;
    for(int i=0;i<r;i++)cin>>G[i];
    for(int i=0;i<n;i++)for(auto &l:L[i])cin>>l;
    if(!cin || n>54 || wt(G[r-1])>8) return 2;
    visit(0,28,0,(1ull<<n)-1);
}
