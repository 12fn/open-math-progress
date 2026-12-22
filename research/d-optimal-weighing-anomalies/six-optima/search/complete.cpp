#include "trees.h"
int n,s;
long long nodes,sols;
U domain,mask;
void extend(int start,int m,int low){
 ++nodes;
 int x=start;
 U choices=0;
 if(start<0){
  int best=100;
  LOOP(i,mask){
   if(i>=m)break;
   int r=3-pc(adj[i]);
   U c=(i<30?domain:mask)&~near6(i);
   int a=pc(c);
   if(a<r)return;
   int cost=(a==r?0:a-r+1);
   if(cost<best)best=cost,x=i,choices=c;
  }
  if(x<0){ if(m<n)return;
   sols++;
   cout<<n;
   for(int i=14;i<n;i++)cout<<" "<<adj[i];
   cout<<"\n";
   return;
  }
 }else choices=(x<30?domain:mask)&~near6(x)&-B(low);
 if(m<n)choices&=B(m+1)-1;
 LOOP(y,choices){
  toggle(x,y);
  bool fx=pc(adj[x])==3,fy=pc(adj[y])==3;
  if(fx){mask^=B(x);domain&=~B(x);}
  if(fy)mask^=B(y),domain&=~B(y);
  extend(fx?-1:x,max(m,int(y+1)),y+1);
  if(fy){mask|=B(y);if(y>=30)domain|=B(y);}
  if(fx){mask|=B(x);if(x>=30)domain|=B(x);}
  toggle(x,y);
 }
}
int main(int argc,char**argv){
 n=atoi(argv[1]);
 toggle(0,1); for(int i=2;i<30;i++)toggle(i,(i-2)/2);
 U a;
 int old=-1;
 while(cin>>s>>a){
  if(32-2*s>3*(n-30))continue;
  if(s!=old){cerr<<"start "<<s<<" time "<<clock()/1e6<<" nodes "<<nodes<<" sols "<<sols<<endl;old=s;}
  LOOP(b,a)toggle(14+b/8,22+b%8);
  mask=domain=B(n)-B(30);
  for(int i=14;i<30;i++)if(pc(adj[i])<3)mask|=B(i);
  // choose only already introduced vertices
  extend(-1,30,0);
  LOOP(b,a)toggle(14+b/8,22+b%8);
 }
 cerr<<"end time "<<clock()/1e6<<" nodes "<<nodes<<" sols "<<sols<<endl;
}
