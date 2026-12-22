#include <iostream>
#include <algorithm>
#include <cstdlib>
using namespace std;
int n,k,t,P[50],stepval[50],ans;
long long nodes;
// Follow the already assigned differences of consecutive window sums.
bool possible(int i,int dx){
    int v=0,low=0,high=0;
    for(int j=(i-t+n)%n;j<i;j=(j-t+n)%n){
        v-=stepval[j];low=min(v,low);high=max(v,high);
    }
    v=dx;low=min(v,low);high=max(v,high);
    for(int j=(i+t)%n;j<i;j=(j+t)%n){
        v+=stepval[j];low=min(v,low);high=max(v,high);
    }
    return high-low<=3;
}
void run(int i,unsigned long long left){
 ++nodes;
 if(i==n-1){
  if(P[i]>3)return;
  for(int r=0;r<n;r++){
   int s=0;
   for(int h=0;h<k;h++)s+=2*P[((r+h)*t)%n]-(n-1);
   if(abs(s)>3)return;
  }
  ans++;return;
 }
 // Allow a last step back to zero. Require a connected remainder.
 if(!(left&14))return;
 int c=P[i];
 auto u=left|(1ULL<<c);
 if((u&~(u<<1|u<<2|u<<3))&(u-1))return;
 // Each unused label needs two available neighbors within distance 3.
 for(auto rest=left;rest;rest&=rest-1){
   int x=__builtin_ctzll(rest);
   if(__builtin_popcountll(((u|1)<<3) >> x & 119)<2)return;
 }
 for(int v=max(1,c-3);v<=min(n-1,c+3);v++)if((left>>v&1)&&possible(i,v-c)){
   stepval[i]=v-c;P[i+1]=v;
   run(i+1,left^(1ULL<<v));
 }
}
int main(){
 for(auto [N,K]:{pair{30,11},pair{34,13},pair{36,11}}){
  n=N;k=K;
  for(t=1;t*k%n!=1;t++){}
  nodes=ans=0;run(0,(1ULL<<n)-2);
  cout<<n<<" "<<k<<" nodes "<<nodes<<" successes "<<ans<<endl;
  if(ans)return 1;
 }
}
