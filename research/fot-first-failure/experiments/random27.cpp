#include <bit>
#include <iostream>
#include <cassert>
#include <algorithm>
#include <cstdint>
using namespace std;
using M=uint64_t;
M L[28],A,C,F,D=((1ull<<63)-(1ull<<54));
int n=28,b=63;
long long nodes;
bool mono;
int cost(int i,M p){
    int k=popcount(p);
    if(k>=5 || (k==4 && (!(C>>i&1) || (mono && !(F>>i&1) && !(p&D) && (!(p&A)||!(p&~A)) ))))return k-4;
    return k;
}
unsigned short choices[28][512][6];
int lim[28][512],mapping[28][512];
int mainloop(M yes,M no,M rows,int slack);
M answers[100];
M witness;
int cls;
int rec(M yes,M no,M rows,int slack){
    nodes++;
    if(popcount(yes)>29 || popcount(no)>61 || popcount(yes&D)>slack)return 0;
    M freebits=~(yes|no);
    int best=-1,small=100000,forced=0;
    M ys=0,ns=0;
    if(!rows){
        int colors=(bool(yes&D)+bool(yes&A)+bool(yes&~(A|D)));
        if(popcount(yes)>=2 && popcount(yes&D)+8-slack <=4*(colors-1)){
            witness=yes;return 1;
        }
        return 0;
    }
    for(M u=rows;u;u&=u-1){
        int i=countr_zero(u);
        M s=L[i]&yes, f=L[i]&freebits;
        int a=popcount(s),q=popcount(f);
        int t=4+((C>>i)&1);
        if(t==5 && mono && !(F>>i&1)) {
            M l=L[i]&A,r=L[i]&~A&~D;
            if(!(s&D)) if((popcount(l)==4 && !(s&r)&& !(no&l)) ||
               (popcount(r)==4 && !(s&l)&& !(no&r)))t=4;
        }
        int req=a+q<t ? a : min(a,max(a-4,t-4));
        if(req>slack)return 0;
        forced+=req;
        if(forced+popcount(yes&D)>slack)return 0;
        int value=10*q+(9-a) - 25*((C>>i)&1) - 7*(t-4);
        if(value<small){small=value;best=i;}
    }
    if(forced+popcount(yes&D)==slack){ ns|=D&freebits;
        for(M u=rows;u;u&=u-1){
            int i=countr_zero(u);
            M s=L[i]&yes, f=L[i]&freebits;
            int a=popcount(s),q=popcount(f);
            int t=4+((C>>i)&1);
            if(t==5 && mono && !(F>>i&1)){
                M l=L[i]&A,r=L[i]&~A&~D;
                if(!(s&D)) if((popcount(l)==4 && !(s&r)&& !(no&l)) ||
                   (popcount(r)==4 && !(s&l)&& !(no&r)))t=4;
            }
            if(a>=t || a+q<t)ns|=f;
            else if(a>t-4 && a+q==t)ys|=f;
            if(t==4&&(C>>i&1)&&a&&a<4){
                M l=L[i]&A,r=L[i]&~(A|D);
                if(s&l){ys|=l&f;ns|=f&~l;}
                if(s&r){ys|=r&f;ns|=f&~r;}
            }
        }
        if(ys&ns)return 0;
        if(ys||ns)return rec(yes|ys,no|ns,rows,slack);
    }
    M s=L[best]&yes,f=L[best]&freebits;
    for(M e=0;;e=(e-f)&f){
        int c=cost(best,s|e);
        if(c<=slack && rec(yes|e,no|(f^e),rows^(1ull<<best),slack-c))return 1;
        if(e==f)break;
    }
    return 0;
}
int main(int argc,char**argv){
    cin>>n>>b;
    assert(n==27 && b==63);
    mono=argc>1;
    for(int h=0;h<b;h++){
        int x;cin>>x;A|=M(h<27)<<h;
        for(int j=0;j<4;j++){cin>>x;if(x<27)L[x]|=1ull<<h;}
    }
    int r;cin>>r;for(int j=0;j<r;j++){int i;cin>>i;C|=1ull<<i;}
    int f;cin>>f; for(int k=0;k<f;k++){int i;cin>>i;F|=1ull<<i;}
    if(rec(0,0,(1ull<<n)-1,8)){
        cout<<"found "<<popcount(witness)<<" on "<<nodes<<" nodes"<<endl;
        for(int j=0;j<b;j++)if((witness>>j)&1)cout<<j<<" ";
        cout<<endl;
        for(int i=0;i<n;i++)cout<<popcount(witness&L[i])<<" ";
        cout<<endl;
    }else cout<<"none "<<nodes<<endl;
}
