// Independent heuristic.  Usage: find order palette seed rounds [steps]
#include <bits/stdc++.h>
using namespace std;
using Mask=uint64_t;
int q,p,h,f,n,k,N;
mt19937 rng;
int R(int m){return uint64_t(rng())*m>>32;}
double U(){return ldexp(double(rng()),-32);}
int add(int a,int b,int c=1){
 int ret=0;
 for(int j=1;j<q;j*=p,a/=p,b/=p)ret+=((a%p+c*(b%p))%p)*j;
 return ret;
}
int mul(int a,int b){
 int s=0;
 for(;b;b/=p){
  s=add(s,a,b%p);
  a*=p; a=add(a%q,f,p-a/q);
 }
 return s;
}
vector<vector<int>> g,counts;
vector<int> col;
vector<Mask> maskv;
vector<unordered_map<Mask,int>> tab;
void setup(){
 for(p=2;q%p;p++);
 for(int i=q;i>1;i/=p)h++;
 for(f=1;f<q;f++){
  bool ok=true;
  for(int i=1;i<q&&ok;i++)for(int j=1;j<q;j++)if(!mul(i,j)){ok=false;break;}
  if(ok) break;
 }
 assert(f<q);
 n=q*q+q+1;N=2*n;
 g.resize(N); col.resize(N); maskv.resize(N);
 counts.assign(N,vector<int>(k)); tab.resize(k);
 auto edge=[](int a,int b){g[a].push_back(b+n);g[b+n].push_back(a);};
 for(int a=0;a<q;a++){
  for(int b=0;b<q;b++){
   for(int x=0;x<q;x++)edge(x*q+add(mul(a,x),b),a*q+b);
   edge(q*q+a,a*q+b);
   edge(a*q+b,q*q+a);
  }
  edge(n-1,q*q+a);edge(q*q+a,n-1);
 }
 edge(n-1,n-1);
}
constexpr int W=3;
int init(){
 for(auto &t:tab)t.clear();
 for(int i=0;i<N;i++)col[i]=R(k);
 int cost=0;
 for(int i=0;i<N;i++){
  fill(counts[i].begin(),counts[i].end(),0); maskv[i]=0;
  for(int j:g[i]){
   counts[i][col[j]]++;
   maskv[i]|=1ULL<<col[j];
   if(i<n&&col[i]==col[j])cost+=W;
  }
  cost+=tab[col[i]][maskv[i]]++>0;
 }
 return cost;
}
inline int removev(int i){
 auto& t=tab[col[i]];auto it=t.find(maskv[i]);
 if(--it->second>0)return -1;
 t.erase(it);return 0;
}
inline int insertv(int i){return tab[col[i]][maskv[i]]++>0;}
int change(int i,int c){
 int a=col[i];
 int d=W*(counts[i][c]-counts[i][a]);
 d+=removev(i);col[i]=c;d+=insertv(i);
 for(int j:g[i]){
  Mask m=maskv[j];
  if(--counts[j][a]==0)m^=1ULL<<a;
  if(counts[j][c]++==0)m^=1ULL<<c;
  if(m!=maskv[j]){d+=removev(j);maskv[j]=m;d+=insertv(j);}
 }
 return d;
}
int main(int argc,char**argv){
 q=atoi(argv[1]); k=atoi(argv[2]); rng.seed(atoi(argv[3]));assert(k<64);
 setup();int best=INT_MAX;
 int rounds=atoi(argv[4]),steps=argc>5?atoi(argv[5]):N*400;
 for(int r=0;r<rounds;r++){
  int cost=init();
  for(int t=0;t<steps;t++){
   double temp=(.48+.013*q)*exp(-2.4*t/steps);
   int i=R(N);
   if(U()<.55){
    for(int u=0;u<min(100,N);u++,i=R(N)){
     if(counts[i][col[i]])break;
     if(tab[col[i]][maskv[i]]>1){
      if(R(5))i=g[i][R(q+1)];
      break;
     }
    }
   }
   int a=col[i],c=R(k);
   for(int u=0;(c==a||counts[i][c])&&u<k;u++)c=R(k);
   if(c==a)continue;
   int b=-1,B=0;
   if(U()<.16){
    b=R(n)+(i>=n?n:0);
    if(col[b]==a)continue;
    c=col[b];B=change(b,a);
   }
   int d=change(i,c)+B;
   if(d<=0||U()<exp(-d/temp))cost+=d;
   else {change(i,a);if(b>=0)change(b,c);}
   if(cost<best){
    best=cost;
    if(best<10)cerr<<q<<" "<<k<<" r="<<r<<" t="<<t<<" best="<<cost<<"\n";
    if(!cost){
     cout<<q<<" "<<k<<" "<<f<<"\n";
     for(int j=0;j<N;j++)cout<<col[j]<<(j%n==n-1?'\n':' ');
     return 0;
    }
   }
  }
 }
 cerr<<"failed "<<q<<" "<<k<<" best="<<best<<"\n";return 1;
}
