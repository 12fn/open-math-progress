// face-record strip bound: k squares + k octagons per row (floating-point estimate, not a certificate)
// state = set partition of L=k+1 (plus a few transient) frontier vertices, 4 bits per label
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef unordered_map<u,double> M; int n=0;
u canon(int*a,int n){int d[16];memset(d,-1,sizeof d);int c=0;u r=0;for(int i=0;i<n;i++){if(d[a[i]]<0)d[a[i]]=c++;r|=(u)d[a[i]]<<(4*i);}return r;}
void un(u s,int*a){for(int i=0;i<n;i++)a[i]=s>>(4*i)&15;}
M nw(M&m){M o;o.reserve(m.size()*2);int a[16];for(auto&[s,c]:m){un(s,a);int k=0;for(int i=0;i<n;i++)k=max(k,a[i]+1);a[n]=k;o[canon(a,n+1)]+=c;}n++;return o;}
M ed(M&m,int i,int j){M o;o.reserve(m.size()*2);int a[16];for(auto&[s,c]:m){un(s,a);if(a[i]==a[j])continue;o[s]+=c;int x=a[i],y=a[j];for(int k=0;k<n;k++)if(a[k]==y)a[k]=x;o[canon(a,n)]-=c;}return o;}
M dr(M&m,int i){M o;o.reserve(m.size()*2);int a[16];for(auto&[s,c]:m){un(s,a);int k=0;for(int j=0;j<n;j++)k+=a[j]==a[i];if(k==1)continue;for(int j=i;j<n-1;j++)a[j]=a[j+1];o[canon(a,n-1)]+=c;}n--;return o;}
int main(int c,char**v){for(int q=1;q<c;q++){int L=atoi(v[q])+1;n=L;int a[16];for(int i=0;i<L;i++)a[i]=i;M m;m[canon(a,L)]=1;double z=0,p=0;
 for(int it=0;it<40;it++){vector<int>f;for(int i=0;i<L;i++)f.push_back(i);auto at=[&](int x){return int(find(f.begin(),f.end(),x)-f.begin());};
  auto N=[&](int x){m=nw(m);f.push_back(x);};auto E=[&](int x,int y){m=ed(m,at(x),at(y));};auto D=[&](int x){int i=at(x);m=dr(m,i);f.erase(f.begin()+i);};
  for(int x=0;x<L;x++){int S=100+x,W=200+x,Ea=300+x,No=400+x;bool l=x==L-1;N(S);E(x,S);D(x);N(W);E(S,W);if(x){E(Ea-1,W);D(Ea-1);}if(!l){N(Ea);E(S,Ea);D(S);N(No);E(W,No);E(Ea,No);}else{D(S);N(No);E(W,No);}D(W);}
  // frontier is already N0..N_{L-1} in order
  double b=0;for(auto&[s,c]:m)b=max(b,fabs(c));for(auto&[s,c]:m)c/=b;p=z;z=b;if(it&&fabs(z-p)<1e-11*z)break;}
 printf("k=%d states %zu lambda %.6f last rel change %.1e  lambda^(1/4k) = %.9f\n",L-1,m.size(),z,fabs(z-p)/z,pow(z,1.0/(4*(L-1))));fflush(stdout);}}
