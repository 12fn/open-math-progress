// Sections 17 and 18, k < 7. Forward matrix method adapted from the referee's
// audit-astra/families.cpp. Every suffix begins by doubling y against x.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
using namespace std;

using Triple = array<int,3>;
using Matrix = array<Triple,3>;
int e=9, a=128, depth=13;
array<int,3> slopes={3,7,0};
set<int> forbidden[28];

// S maps the initial contents to the current ones. The first initial
// content is P dotted with the current contents, divided by 2^length.
void pour(Matrix& S, Triple& P, int i, int j){
    for(int t=0;t<3;t++){
        S[j][t]-=S[i][t];
        S[i][t]*=2;
    }
    P[i]+=P[j];
    for(int t=0;t<3;t++)if(t!=i)P[t]*=2;
}

void visit(Matrix S, Triple P, int length){
    if(5*min({P[0],P[1],P[2]})>a)return;
    for(int t=0;t<3;t++){
        int i=(t+1)%3, j=(t+2)%3;
        int low=2*P[t], high=P[i]+P[j];
        if(low>high)swap(low,high);
        if(low==high||5*low>2*a)continue;
        int w=S[j][2]-S[i][2];
        int u=S[i][0]-S[j][0]+w, v=S[i][1]-S[j][1]+w;
        if(!v){cerr<<"Unexpected vertical line\n";exit(1);}
        int g=gcd(gcd(u,v),w)*(v>0?1:-1);
        u/=g;v/=g;w/=g;
        for(int k=max(0,e-length);k<7;k++){
            int T=1<<k;
            if(v*T%(4*a))continue;
            for(int ell=length;ell<=depth;ell++){
                long long R=1LL<<(k+ell-e+2);
                if(5*R*low>(2<<length)||28*R*high<(10<<length))continue;
                for(int C:slopes)if(C){
                    if(C==27&&k==6){
                        // Allow either vessel to reverse, without the m=0 test.
                        for(int r=1;r<a;r+=2)for(int sign:{1,-1})
                            if((4LL*a*w-sign*1LL*v*T*r)%(a*(v&-v))==0)
                                forbidden[C].insert(r);
                        continue;
                    }
                    long long p=5LL*a*w-T*C*v;
                    if(max(25*p,28*p)*R<25LL*a*(u-T*v))continue;
                    if(1000*min(25*p,28*p)*R>25LL*a*(1000LL*u+v))continue;
                    for(int r=1;r<a;r+=2)
                        if((4LL*a*w-1LL*v*T*r)%(a*(v&-v))==0)forbidden[C].insert(r);
                }
            }
        }
    }
    if(length==depth)return;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        Matrix next=S;
        Triple weights=P;
        pour(next,weights,i,j);
        visit(next,weights,length+1);
    }
}

int main(int argc,char** argv){
    if(argc==2 && string(argv[1])=="--ten"){
        e=10; a=256; depth=15; slopes={7,13,27};
    }else if(argc!=1)return 1;
    Matrix S={Triple{1,0,0},Triple{0,1,0},Triple{0,0,1}};
    Triple P={1,0,0};
    pour(S,P,1,0);
    visit(S,P,1);
    for(int C:slopes)if(C){
        cout<<C;
        for(int r:forbidden[C])cout<<" "<<r;
        cout<<"\n";
    }
}
