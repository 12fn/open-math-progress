// Standalone replay of the incidence instances from check/plane.py.
// Bitsets here are indexed by lines. Use only ordinary subset enumeration
// and a bound of four per row until the final two rows.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Lines=bitset<91>;
void require(bool ok){ if(!ok){cerr<<"leaf verification failed\n"; exit(1);} }
int R, width[10];
Lines point[10][8], hit[10][256];
vector<int> choices[10][5];
string proof;
size_t at=0;

struct State {
    Lines one,two,three,four;
    State with(Lines h) const {
        return {one|h,two|(one&h),three|(two&h),four|(three&h)};
    }
    int possible(int i) const {
        int mask=0;
        for(int j=0;j<width[i];++j)
            if((point[i][j]&four).none()) mask|=1<<j;
        return mask;
    }
};
int pop(int x){return int(bitset<8>(x).count());}
void replay(int i,int taken,const State& s){
    int lower=max(0,28-taken-4*(R-i-1));
    if(lower>4) return;
    if(i==R-2){
        int before=min(4,pop(s.possible(i+1)));
        lower=max(0,28-taken-before);
        if(lower>4) return;
    }
    for(int u:choices[i][lower]){
        Lines h=hit[i][u];
        if((h&s.four).any()) continue;  // would exceed the cap
        State t=s.with(h);
        int n=taken+pop(u);
        if(i<R-2) replay(i+1,n,t);
        else {
            // The certificate must give exactly the available final positions.
            int m=t.possible(R-1);
            const char *hex="0123456789abcdef";
            require(at+2<=proof.size() && proof[at]==hex[m/16] && proof[at+1]==hex[m%16]);
            at+=2;
            require(n+min(4,pop(m))<28);
        }
    }
}

int main(){
    cin>>R;require(2<=R && R<=10);
    for(int i=0;i<R;++i){
        cin>>width[i];require(2<=width[i] && width[i]<=8);
    }
    for(int i=0;i<R;++i)for(int j=0;j<width[i];++j){
        for(int k=0;k<10;++k){
            int l=-1;cin>>l;require(0<=l && l<91); point[i][j].set(l);
        }
        require(point[i][j].count()==10);
    }
    cin>>proof;require(bool(cin));
    for(int i=0;i<R;++i){
        Lines row=point[i][0]&point[i][1];
        require(row.count()==1);
        for(int a=0;a<R;++a)for(int b=0;b<width[a];++b)
            require((row&point[a][b]).any()==(a==i));
        for(int u=(1<<width[i])-1;u>=0;--u){
            for(int j=0;j<width[i];++j)if(u&(1<<j)){
                Lines h=point[i][j]&~row;
                require((hit[i][u]&h).none());  // no double increment
                hit[i][u]|=h;
            }
            if(pop(u)<=4)
                for(int k=0;k<=pop(u);++k) choices[i][k].push_back(u);
        }
    }
    replay(0,0,State{});
    require(at==proof.size());
}
