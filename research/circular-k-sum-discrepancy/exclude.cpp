// Exhaust all doubled deviation strings at a proposed bound of 3.
// The constants below restrict the program to the three claimed cases.
#include <algorithm>
#include <iostream>
#include <utility>
using namespace std;
int n,t,d[36],offset;
long long nodes;

bool append(int value, unsigned long long &seen){
    // All sums have odd parity since t is odd.
    if(abs(value)>=n)return false;
    auto b=1ULL<<((value+n-1)/2);
    if(seen&b)return false;
    seen|=b;
    return true;
}
bool extend_prefix(int i,int sum,int rolling,unsigned long long seen){
    ++nodes;
    if(i==n){
        if(sum!=0)return false;
        for(int j=0;j<t-1;j++){
            rolling+=d[j]-d[j+n-t];
            if(!append(rolling,seen))return false;
        }
        return true;
    }
    for(int x=-3;x<=3;x+=2){
        if(abs(sum+x)>3*(n-1-i))continue;
        d[i]=x;
        int z=rolling+x-(i<t?0:d[i-t]);
        if(i<t && abs(n-1-z)>3*(t-i-1))continue;
        if(offset<=i && i<offset+t){
            int partial=0;
            for(int j=offset;j<=i;j++)partial+=d[j];
            if(abs(1-n-partial)>3*(offset+t-i-1))continue;
        }
        auto u=seen;
        if(i>=t-1 && !append(z,u))continue;
        if(extend_prefix(i+1,sum+x,z,u))return true;
    }
    return false;
}
int main(){
    for(auto [N,T]:{pair{30,11},pair{34,13},pair{36,13}}){
        n=N;t=T;
        cout<<"n "<<n<<" t "<<t<<"\n";
        for(offset=(n+1)/3;offset<=n/2;offset++){
            nodes=0;
            if(extend_prefix(0,0,0,0)){cerr<<"unexpected solution\n";return 1;}
            cout<<"offset "<<offset<<" nodes "<<nodes<<" none\n";
        }
    }
}
