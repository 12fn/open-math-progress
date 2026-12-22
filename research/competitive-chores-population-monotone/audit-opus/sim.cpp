// Simulation with iid exponential costs, support enumeration and Definition 4 conditions. No bins/sorting.
#include <bits/stdc++.h>
using namespace std;
int main(){ mt19937_64 g(20261222); exponential_distribution<double> ex(3.7);
 for(int n=2;n<=8;n++){ long N=n<=6?400000:200000; vector<long> c(2*n+2); 
  for(long it=0;it<N;it++){ vector<double>a(n),b(n); for(int i=0;i<n;i++)a[i]=ex(g),b[i]=ex(g);
   vector<vector<double>> prof;
   for(int mix=-1;mix<n;mix++) for(int S=0;S<(1<<n);S++){ if(mix>=0&&(S>>mix&1))continue;
     int k=__builtin_popcount(S); double p=mix<0?k:n*a[mix]/(a[mix]+b[mix]),q=n-p; if(p<=0||q<=0)continue;
     double w=p-k; if(mix>=0&&(w<=0||w>=1))continue;
     bool ok=true; vector<double>U(n);
     for(int i=0;i<n&&ok;i++){double ca=a[i]/p,cb=b[i]/q; if(i==mix)U[i]=ca; else if(S>>i&1){ok=ca<=cb;U[i]=ca;} else {ok=cb<=ca;U[i]=cb;}}
     if(!ok)continue; bool nw=true; for(auto&V:prof){double d=0;for(int i=0;i<n;i++)d=max(d,fabs(V[i]-U[i])/U[i]); if(d<1e-13)nw=false;}
     if(nw)prof.push_back(U);}
   c[min<size_t>(prof.size(),2*n+1)]++; }
  double chi=0,sum=0,bad=0; printf("n=%d N=%ld\n",n,N);
  for(int m=0;m<=2*n+1;m++){ if(m%2==1&&m<=2*n-1){int j=(m+1)/2; double pr=j/(double)n; for(int i=0;i<j;i++)pr*=(n-i)/(double)n; sum+=pr; chi+=pow(c[m]-N*pr,2)/(N*pr); printf("  %d: %.5f vs %.5f\n",m,c[m]/(double)N,pr);} else bad+=c[m];}
  printf("  formula sum %.12f  chi2 %.2f on %d df  even/zero/over counts %.0f\n",sum,chi,n-1,bad);
 }}
