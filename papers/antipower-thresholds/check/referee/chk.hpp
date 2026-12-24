// exact factor-class test: suffix array by doubling + LCP (Kasai); no hashing
#include <bits/stdc++.h>
using namespace std;
struct Chk{ string w;int n;vector<int> sa,rk,lcp;
 Chk(const string&s):w(s),n(s.size()),sa(n),rk(n),lcp(n){
  iota(sa.begin(),sa.end(),0);vector<int>t(n);for(int i=0;i<n;i++)rk[i]=w[i];
  for(int h=1;;h*=2){auto key=[&](int i){return make_pair(rk[i],i+h<n?rk[i+h]:-1);};
   sort(sa.begin(),sa.end(),[&](int a,int b){return key(a)<key(b);});
   t[sa[0]]=0;for(int i=1;i<n;i++)t[sa[i]]=t[sa[i-1]]+(key(sa[i-1])<key(sa[i]));rk=t;if(rk[sa[n-1]]==n-1||h>n)break;}
  int h=0;for(int i=0;i<n;i++){if(rk[i]){int j=sa[rk[i]-1];while(i+h<n&&j+h<n&&w[i+h]==w[j+h])h++;lcp[rk[i]]=h;if(h)h--;}else h=0;}}
 // power: run of matches w[t]==w[t+d] of length >= (k-1)d
 bool power(int k,int*ps=0,int*pd=0){for(int d=1;d*k<=n;d++){int run=0;for(int t=0;t+d<n;t++){run=w[t]==w[t+d]?run+1:0;if(run>=(k-1)*d){if(ps)*ps=t-run+1,*pd=d;return true;}}}return false;}
 bool anti(int r,int*ps=0,int*pb=0,int step=1){vector<int>c(n);for(int b=1;b*r<=n;b+=step){int id=0;for(int i=0;i<n;i++){if(i&&lcp[i]<b)id++;c[sa[i]]=id;}
   for(int s=0;s+b*r<=n;s++){bool ok=true;for(int i=1;i<r&&ok;i++)for(int j=0;j<i;j++)if(c[s+i*b]==c[s+j*b]){ok=false;break;}if(ok){if(ps)*ps=s,*pb=b;return true;}}}return false;}
};
