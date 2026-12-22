// Unoriented Brandt-Lickorish-Millett-Ho polynomial at z=3 mod 2^64.
// Read a list of arc labels in 4 consecutive ports per crossing.
// Port 0 under, except at vertex zero when the flag is set.
#include <iostream>
#include <cstdint>
#include <stdexcept>
using namespace std;
using U=uint64_t;
const U z=3, delta=2*0xaaaaaaaaaaaaaaabULL-1;
struct Map {
 int n;
 unsigned char e[128];
 U live,flip;
 void join(int x,int y){e[x]=y;e[y]=x;}
 U smooth(int c,int b)const{
    Map d=*this;
    d.live^=U(1)<<c;
    U extra=1;
    for(int j:{0,2}){
        int x=4*c+b+j,y=4*c+((b+j+1)%4);
        if(d.e[x]==y)extra*=delta;
        else d.join(d.e[x],d.e[y]);
    }
    // The empty link has value inverse(delta) = -3.
    return d.live?extra*d.value():extra*0xfffffffffffffffdULL;
 }
 U value()const{
    Map d=*this;
    U seen=0,res=0,sign=1,components=0;
    bool used[128]={};
    for(int a=0;a<4*n;a++)if(!used[a]&&(live>>(a/4)&1)){
        components++;
        int x=a;
        do {
            U bit=U(1)<<(x/4);
            if(!(seen&bit)){
                seen|=bit;
                if(!((x^(flip>>(x/4)))&1)){
                    res+=sign*z*(d.smooth(x/4,0)+d.smooth(x/4,1));
                    d.flip^=bit;
                    sign=-sign;
                }
            }
            used[x]=used[x^2]=true;
            x=e[x^2];
        }while(x!=a);
    }
    while(--components)sign*=delta;
    return res+sign;
 }
};
int main(){
 int n,f;
 while(cin>>n>>f){
    if(n<1||n>32)return 2;
    Map d{n,{},(U(1)<<n)-1,U(f)};
    int idx[129]={};
    for(int i=0;i<n*4;i++){
        int a;if(!(cin>>a)||a<1||a>2*n||idx[a]<0)return 3;
        if(idx[a]){d.join(i,idx[a]-1);idx[a]=-1;}
        else idx[a]=i+1;
    }
    cout<<d.value()<<endl;
 }
}
