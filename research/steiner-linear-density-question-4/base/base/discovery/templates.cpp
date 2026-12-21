#include<cstdint>
#include<algorithm>
#include<array>
#include<vector>
#include<map>
#include<set>
#include<tuple>
#include<iostream>
#include<cstdlib>
using namespace std;
using T = array<int,3>;
using I = unsigned __int128;
const int P=100;
I bit(int i){return I(1)<<i;}
int number(I x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int indexOf(I x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
struct Option{I mask; T tri;};
vector<Option> opt[128]; I same[128];
vector<T> selected;
int budget;
bool rec(I pool,I todo,int left){
 if(!todo)return true;
 if(!left || number(todo)>3*left || --budget<0)return false;
 int best=1000;
 I pick=todo;
 int j=0;
 while(pick){
   int i=indexOf(pick); pick&=pick-1;
   int k=0;
   for(auto& a:opt[i]) if(!(a.mask&~pool)) ++k;
   if(!k)return false;
   if(k<best){best=k;j=i;if(k==1)break;}
 }
 for(auto& a:opt[j]) if(!(a.mask&~pool)){
    I change=a.mask&~todo;
    I need=todo;
    while(change){ int i=indexOf(change);need|=same[i];change&=change-1;}
    if(rec(pool^a.mask,need^a.mask,left-1)){
     selected.push_back(a.tri);return true;
    }
    if(budget<0)return false;
 }
 return false;
}
struct Model{
 int r,h,S,U,g,rev,mode,rad,low;
 int t=2*P+h,s=t+S,u=t+U,v=18*t+r,H=v/2,N=H-2*s,k=5*t+low;
 int q=v%3==0?v/3:-1;
 vector<T> rows;
 vector<int> skip;
 map<T,int> owner;
 T row(int j){
   int i=j,l=(j+u+rev)%(2*u+1),m=i+l-u;
   if(mode==1) l=2*u-m;
   if(mode==2) i=2*u-m;
   int x=s+1+i,y=s+2*u+2+g+l;
   return {x,y,x+y};
 }
 void build(int &best,int cap){
  int D=(r/6-1)-S-2*U;
  int free[20*P]={};
  for(int x=s+1;x<=N;x++)if(x!=q)free[x]=1;
  for(int j=0;j<=2*u;j++){
    T a=row(j);
    if(!free[a[0]]||!free[a[1]]||!free[a[2]]||a[2]<k){
        skip.push_back(j); continue;
    }
    for(int z:a)free[z]=0;
    if(min(j%P,P-j%P)<=rad){rows.push_back(a);owner[a]=j;}
  }
  if(int(skip.size())+D>=best)return;
  vector<int>A;
  for(int x=s+1;x<=N;x++)if(free[x])A.push_back(x);
  int ne=A.size();
  for(auto &a:rows) for(int x:a)A.push_back(x);
  int n=A.size(); if(n>126 || ne/3>=best) return;
  for(int i=0;i<n;i++){
    opt[i].clear();
    same[i]=i<ne?0:(I(7)<<(ne+3*((i-ne)/3)));
    free[A[i]]=i+1;
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(A[i]<A[j]){
      int x=A[i],y=A[j],z=min(x+y,v-x-y);
      if(z<k || y>=z || !free[z])continue;
      int l=free[z]-1;
      I mask=bit(i)|bit(j)|bit(l);
      if(same[i]==mask)continue;
      for(int id:{i,j,l})opt[id].push_back({mask,{x,y,z}});
  }
  for(int i=0;i<n;i++)stable_sort(opt[i].begin(),opt[i].end(),[&](auto a,auto b){return number(a.mask&(bit(ne)-1))>number(b.mask&(bit(ne)-1));});
  budget=cap;selected.clear();
  if(!rec(bit(n)-1,bit(ne)-1,best-1))return;
  for(auto &a:rows)for(int x:a){
    bool used=false;
    for(auto &b:selected)if(find(b.begin(),b.end(),x)!=b.end())used=true;
    if(used){skip.push_back(owner[a]);break;}
  }
  best=selected.size();
  sort(skip.begin(),skip.end());sort(selected.begin(),selected.end());
  cout<<r<<" "<<h<<" "<<low<<" "<<best<<" : "<<S<<" "<<U<<" "<<g<<" "<<rev<<" "<<mode<<" :";
  for(int j:skip)cout<<" "<<j;
  cout<<" :";
  for(auto a:selected)for(int x:a)cout<<" "<<x;
  cout<<endl;
 }
};
int main(int argc,char**argv){
 for(int r:{1,3,9,13,15})for(int h:{0,1}){
   if(argc>3 && r!=atoi(argv[3]))continue;
   int top=(5*r+19)/18;
   for(int low=top;low>=top-atoi(argv[1]);low--){
     int best=20;
     for(int rad:{1,2,3,4})
     for(int mode:{0,1,2})for(int S:{0,-1,1,-2,2})for(int U:{0,-1,1,-2,2})for(int g:{0,1,-1,2,-2})for(int rev:{0,1}){
        Model m{r,h,S,U,g,rev,mode,rad,low};
        if(2*S+3*U+3+g+2*rad+2<low)continue;
        m.build(best,atoi(argv[2]));
     }
     if(best<=6 || (best<20 && low<=top-2)) break;
   }
 }
}
