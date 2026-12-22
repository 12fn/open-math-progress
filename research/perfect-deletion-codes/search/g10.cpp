#include<bits/stdc++.h>
using namespace std;
using U=__uint128_t;
U bit(int i){return U(1)<<i;}
int pop(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int first(U x){return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int q=10,z,t;
U E[1024],All,D,adj[10];
vector<U> V[1024],opts[12];
map<U,string> W;
void build(string w,U b,int s){
 if(w.size()==5){if(!W.count(b))V[s].push_back(b),W[b]=w;return;}
 for(int i=0;i<q;i++){U a=b;for(auto x:w)a|=bit((x-48)*q+i);build(w+char(48+i),a,s|1<<i);}
}
int B[12],idx[12],n;
vector<int> pool[6];U sol[12];long long leaves,checked,calls;
bool orient(U a,int l){
 if(l==n)return a==(All|D);
 int i=idx[l];
 for(auto b:opts[i])if(!(a&b)){sol[i]=b;if(orient(a|b,l+1))return true;}
 return false;
}
bool finish(U once){
 leaves++;
 for(int j=0;j<n;j++){
 int i=j;
 U forced=E[B[i]]&once;
 auto &v=opts[i];v.clear();
 for(auto b:V[B[i]])if((b&forced)==forced)v.push_back(b);
 if(!v.size())return false;
 idx[j]=i;
 }
 checked++;
 sort(idx,idx+n,[](int x,int y){return opts[x].size()<opts[y].size();});
 if(!orient(0,0))return false;
 for(int i=0;i<n;i++){for(auto c:W[sol[i]])cout<<c<<" ";cout<<endl;}
 return true;
}
bool dfs(int l,int j,U used,U twice){
 calls++;
 if(l==n)return used==All&&finish(used^twice);
 int k=l<n-t?4:3;
 auto &P=pool[k];
 if(pop(All^used)+pop(E[B[0]]&~twice)*z+ (z==2?pop((E[B[1]]&~E[31])&~twice):0)>12*(n-l)-6*min(t,n-l))return false;
 for(;j<P.size();j++){
 int s=P[j];U e=E[s];
 if((e&twice)||(e&~All))continue;
 B[l]=s;
 if(dfs(l+1,l+1==n-t?0:j+1,used|e,twice|(used&e)))return true;
 }
 return false;
}
int main(int argc,char**v){

 z=atoi(v[1]);t=atoi(v[2]);n=atoi(v[3]);int h=atoi(v[4]);
 for(int s=1;s<1024;s++){
 for(int i=0;i<10;i++)if(s>>i&1)for(int j=0;j<10;j++)if(s>>j&1){
 U b=bit(10*i+j);if(i==j)D|=b;else E[s]|=b,adj[i]|=b;}
 if(pop(s)==3||pop(s)==4)pool[pop(s)].push_back(s);
 }

 All=E[1023];build("",0,0);
 int r=atoi(v[5]);

 vector<vector<int>> G={
 {1,2,3,4,5,67,89},
 {1,2,3,14,15,67,89},
 {2,3,4,15,16,17,89}};
 for(int e:G[r])All^=E[(1<<(e/10))|(1<<(e%10))];
 mt19937 rng(39);
 shuffle(pool[3].begin(),pool[3].end(),rng);shuffle(pool[4].begin(),pool[4].end(),rng);
 for(int u=0;u<1024;u++)if(pop(u)==h){
 D=0;for(int i=0;i<10;i++)if(u>>i&1)D|=bit(11*i);
 if(!z){B[0]=0;if(dfs(0,0,0,0))return 0;}
 else for(int b=0;b<1024;b++)if(pop(b)==5&&!(E[b]&~All)){
 B[0]=b;if(dfs(1,0,E[b],0))return 0;
 }
 if(h!=9)break;
 }
 cerr<<z<<" "<<t<<" "<<n<<" "<<h<<" "<<calls<<" "<<leaves<<" "<<checked<<endl;
}
