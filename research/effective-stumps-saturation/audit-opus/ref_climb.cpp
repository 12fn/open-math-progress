// Referee: annealing that tries to BEAT the claimed values. A failure to beat them is only weak evidence.
#include <bits/stdc++.h>
using namespace std; mt19937_64 rng;
int m,p,d;
int score(const vector<vector<int>>&O){static vector<int>e;e.clear();int X=(1<<m)-1,P=(1<<p)-1;
 for(auto&o:O){int s=0;for(int k=1;k<m;k++){s|=1<<o[k-1];if((o[k-1]<p)!=(o[k]<p)){e.push_back(s^P);e.push_back(X^s^P);}}}
 sort(e.begin(),e.end());e.erase(unique(e.begin(),e.end()),e.end());int c=0;for(int a:e){bool ok=true;for(int b:e)if(b!=a&&(a&b)==b){ok=false;break;}c+=ok;}return c;}
int r(int c){int k=2;while(k*(k-1)/2<c)k++;return k;}
int main(int ac,char**av){m=atoi(av[1]);d=atoi(av[2]);double secs=atof(av[3]);rng.seed(atoi(av[4]));int n=m/2;
 map<int,int>res;for(p=max(1,n-2);p<=n;p++){int best=0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  while(el()<secs){vector<vector<int>>O;for(int j=0;j<d;j++){vector<int>a(p),b(m-p),o;iota(a.begin(),a.end(),0);iota(b.begin(),b.end(),p);shuffle(a.begin(),a.end(),rng);shuffle(b.begin(),b.end(),rng);
     while(a.size()||b.size()){if(b.size()&&(b.size()>a.size()||(o.size()&&o.back()<p)||!a.size())){o.push_back(b.back());b.pop_back();}else{o.push_back(a.back());a.pop_back();}}O.push_back(o);}
   int cur=score(O);best=max(best,cur);double T0=1.0,len=max(1.0,secs/3),st=el();
   for(;;){double x=(el()-st)/len;if(x>1||el()>secs)break;double T=T0*(1-x)+.05;for(int it=0;it<50;it++){auto&o=O[rng()%d];auto old=o;int i=rng()%m,j=rng()%m;if(rng()%3)swap(o[i],o[j]);else{int v=o[i];o.erase(o.begin()+i);o.insert(o.begin()+j,v);}
     int s=score(O);if(s>=cur||exp((s-cur)/T)>(rng()%1000000)/1e6){cur=s;best=max(best,s);}else o=old;}}}
  res[p]=best;}
 long claim=-1;string w;auto C=[](int a,int b){double x=1;for(int i=0;i<b;i++)x=x*(a-i)/(i+1);return (long)llround(x);};
 if(m%2){long D=C(n,n/2)*C(n+1,(n+1)/2)/2;if(d>=D)claim=C(m,n)-1,w="ceiling";else if(2*d<=n+1)claim=2*n*d,w="transition";else if(n>=8&&d<=2*n-2-r(n-2)){int b=n-2,x=min(2*d,n+1);for(int c=1;c<=min(b,d);c++)x=max(x,c+min(2*(d-c),n-r(c)));claim=(2*n-2)*d+x;w="sec11";}else claim=C(m,n)-1,w="strictly below ceiling";}
 else{long D=C(n,(n-1)/2)*C(n,(n+1)/2);if(d>=D)claim=C(m,n-1),w="ceiling";else if(d<n&&!(n==3&&d==2))claim=(m-1)*d,w="transition";else claim=C(m,n-1),w="strictly below ceiling";}
 printf("m=%d d=%d claim %ld (%s) found:",m,d,claim,w.c_str());for(auto&[a,b]:res)printf(" p=%d:%d",a,b);puts("");}
