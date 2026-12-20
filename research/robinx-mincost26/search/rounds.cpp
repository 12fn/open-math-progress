#include<bits/stdc++.h>
using namespace std;
constexpr int N=26, R=25, E=325;
int cost[E][R],u[E],v[E],x[E],old[E],cand[E],masks[N],arr[E],leftn,opt;
long long steps,limit;
mt19937 g;
int score(int*x){int s=0;for(int i=0;i<E;i++)s+=cost[i][x[i]]; return s;}
void run(int n, int val) {
 if(++steps>limit || val>=opt)return;
 if(!n){ opt=val;copy(cand,cand+E,x);return; }
 int key=-1000000,idx=-1,b=0;
 for(int i=0;i<n;++i){
   int e=arr[i],mask=masks[u[e]]&masks[v[e]];
   if(!mask)return;
   int low=1000,next=2000;
   for(int m=mask;m;m&=m-1){
     int w=cost[e][__builtin_ctz(m)];
     if(w<low)next=low,low=w;else if(w<next)next=w;
   }
   b+=low;
   if(b+val>=opt)return;
   int a=next-low-12*__builtin_popcount(mask);
   if(a>key)key=a,idx=i;
 }
 swap(arr[idx],arr[n-1]);int e=arr[n-1],a=u[e],d=v[e];
 int mask=masks[a]&masks[d];
 while(mask && steps<limit){
   int k=-1, w=1000;
   for(int m=mask;m;m&=m-1){
     int r=__builtin_ctz(m);if(cost[e][r]<w)w=cost[e][r],k=r;
   }
   if(w+val>=opt)break;
   int h=1<<k; mask^=h;
   cand[e]=k; masks[a]^=h;masks[d]^=h;
   run(n-1,val+w);
   masks[a]^=h;masks[d]^=h;
 }
 swap(arr[idx],arr[n-1]);
}
int main(int argc,char**argv){
 g.seed(atoi(argv[1]));ifstream in("search/input");
 for(int i=0;i<E;i++){in>>u[i]>>v[i]>>x[i]; for(int &w:cost[i])in>>w;}
 if(argc>3){ifstream f(argv[3]); for(int&a:x)f>>a;}
 int best=score(x);
 for(int it=0;it<50000;it++){
   int k=3+g()%6;limit=20000;
   int mask=0;
   while(__builtin_popcount(mask)<k)mask|=1<<(g()%R);
   leftn=0;opt=0;
   for(int i=0;i<E;i++){cand[i]=x[i]; if(mask>>x[i]&1){arr[leftn++]=i;opt+=cost[i][x[i]];}}
   fill(masks,masks+N,mask);
   steps=0;run(leftn,0);
   if(score(x)<best){
     best=score(x);cerr<<it<<" "<<k<<" "<<best<<" "<<clock()*1e-6<<endl;
     ofstream o(argv[2]); for(int a:x)o<<a<<" ";o<<endl;
   }
 }
}
