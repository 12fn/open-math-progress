// Rosser and Schoenfeld (3.8): pi(2x)-pi(x) > 3x/(5 log x) for ALL real x in [20.5, X]; worst case at right end of each half-integer cell.
#include <cstdio>
#include <cmath>
#include <vector>
int main(){const long long N=600000000LL; // 2x up to N
 std::vector<bool> c(N/2+1,false); // odd only
 for(long long i=3;i*i<=N;i+=2)if(!c[i/2])for(long long j=i*i;j<=N;j+=2*i)c[j/2]=true;
 auto P=[&](long long n){return n==2||(n>2&&(n&1)&&!c[n/2]);};
 long long a=0,b=0,bad=0;double mn=1e9;long long at=0; // a=pi(floor(m/2)), b=pi(m), m=floor(2x)
 long long firstfail=0;
 for(long long m=1;m<N;m++){ if(P(m))b++; if(!(m&1)&&P(m/2))a++;
  if(m<30)continue; double x=(m+1)/2.0,f=3*x/(5*std::log(x)); // sup of f on [m/2,(m+1)/2)
  double q=(b-a)/f; if(q<1+1e-12){ if(m>=41)bad++; else firstfail=m;} if(m>=41&&q<mn){mn=q;at=m;} }
 printf("cells to 2x=%lld bad=%lld min ratio %.5f at 2x=%lld; last failing cell below 41: %lld; ratio at end %.4f\n",N,bad,mn,at,firstfail,(b-a)/(0.6*(N/2)/std::log(N/2.0)));}
