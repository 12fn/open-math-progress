#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int rot(int a,int i=1){return (a&~3)|((a+i)&3);}
struct Move{int t,a,b=-1,c=-1;};
struct Map{
 int n;
 unsigned char e[96];
 void join(int i,int j){e[i]=j;e[j]=i;}
 int next(int i)const{return rot(e[i]);}
 Map change(Move m)const{
   auto [t,a,b,c]=m;Map d=*this;
   if(t==1){
     int x=n+b;
     d.join(x,rot(x)); d.join(a,rot(x,2+c));d.join(e[a],rot(x,3-c)); d.n+=4;
   }else if(t==2){
     int x=n+c,y=n+5-c;
     d.join(x,rot(y,-1));d.join(y,rot(x,-1));
     d.join(a,x+1);d.join(b,y+1);
     d.join(e[a],y+2);d.join(e[b],x+2);d.n+=8;
   }else if(t==3){
     for(int i:{a,next(a),next(next(a))}){
       int j=e[i];for(int k:{i,j}){
         int l=(k==i?j:i)^2,p=d.e[k],q=d.e[l];
         if(p!=l){d.join(l,p);d.join(k,q);}
       }
     }
   }else{
     int u=a/4,v=t==-1?u:next(a)/4;
     auto index=[&](int i){return i-4*((i/4>u)+(v!=u&&i/4>v));};
     d.n-=4*(-t);
     for(int i=0;i<n;i++)if(i/4!=u&&i/4!=v){
        int j=e[i];while(j/4==u||j/4==v)j=e[j^2];
        d.e[index(i)]=index(j);
     }
   }return d;
 }
 bool triangle(int i)const{
    int j=next(i),k=next(j);
    return next(k)==i&&i/4!=j/4&&i/4!=k/4&&j/4!=k/4&&(((i^j)|(i^k))&1);
 }
 pair<U,int> key()const{
    int path[48],idx[96],i=0,s=0,N=n/2;
    for(int j=0;j<N;j++){
       path[j]=i;idx[i]=j;idx[i^2]=-1; s+=(i^j)&1; i=e[i]^2;
    }
    assert(i==0);
    U w[48];int start=0;
    for(int j=0;j<N;j++){
       int a=path[j],b=rot(a);if(idx[b]<0)b^=2;
       w[j]=((idx[b]+N-j)%N)*4+(a&1)+2*(b==rot(a));
       if(w[j]<w[start])start=j;
    }
    for(int j=start+1;j<N;j++)if(w[j]==w[start]){
       for(int t=1;t<N;t++)if(w[(j+t)%N]!=w[(start+t)%N]){
          if(w[(j+t)%N]<w[(start+t)%N])start=j;
          break;
       }
    }
    U h=N;for(int j=0;j<N;j++)h=h*1000000007+w[(j+start)%N];
    return {h,min(s,N-s)/2};
 }
};
struct Node{int parent,depth;Move m;Map d;};
void run(string name,Map initial,int limit,int height,int mode){
 vector<Node> tree;
 unordered_set<U> seen;
 priority_queue<pair<int,int>> queue;
 int goal=-1,steps=0,best=100;
 auto push=[&](Map d,int parent,Move m){
    auto [key,cost]=d.key();
    if(!seen.insert(key).second)return;
    best=min(best,cost);
    int dep=parent<0?0:tree[parent].depth+1;
    int score=(d.n-initial.n)*5+dep+cost*mode;
    int id=tree.size();
    if(cost==1)goal=id;
    tree.push_back({parent,dep,m,d});queue.push({-score,-id});
 };
 push(initial,-1,{0,0});
 while(!queue.empty()&&goal<0&&steps<limit&&tree.size()<1500000){
    steps++;
    int id=-queue.top().second;queue.pop();
    auto d=tree[id].d;
    auto add=[&](Move m){
       Map z=d.change(m);
       if(m.t==1||m.t==2){
         int k=tree.size();tree.push_back({id,tree[id].depth+1,m,z});
         for(int i=d.n;i<z.n;i++)if(z.triangle(i)){
            Move tri={3,i};
            push(z.change(tri),k,tri);
         }
         if(tree.size()==k+1)tree.pop_back();return;
       }
       push(z,id,m);
    };
    bool reduce=false;
    for(int a=0;a<d.n;a++){
       int b=d.next(a);
       if(a==b||(a==d.next(b)&&a/4!=b/4&&((a^b)&1)))reduce=true;
    }
    for(int a=0;a<d.n;a++){
       int b=d.next(a),c=d.next(b);
       if(a==b)add({-1,a});
       if(a==c&&a<b&&a/4!=b/4&&((a^b)&1))add({-2,a});
       if(a<b&&a<c&&d.triangle(a))add({3,a});
       if(!reduce&&d.n<initial.n+4*height&&a<d.e[a])
          for(int j=0;j<2;j++)for(int k=0;k<2;k++)add({1,a,j,k});
       if(!reduce&&d.n+8<=initial.n+4*height&&a!=c&&d.e[a]!=c)
          for(int j=0;j<2;j++)add({2,a,c,j});
    }
 }
 cout<<name<<" "<<steps<<" "<<best;
 vector<Move> path;
 while(goal>0){path.push_back(tree[goal].m);goal=tree[goal].parent;}
 reverse(path.begin(),path.end());
 for(auto [t,a,b,c]:path)cout<<" "<<t<<","<<a<<","<<b<<","<<c;
 cout<<endl;
}
int main(int argc,char**argv){
 string name;int n;
 while(cin>>name>>n){
    Map d{};d.n=n*4;int p[50]={};
    for(int i=0;i<d.n;i++){
       int a;cin>>a;if(p[a])d.join(i,p[a]-1);else p[a]=i+1;
    }
    run(name,d,atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));
 }
 return 0;
}
