// Find compatible pairs of local Pauli bases by elimination in the binary syndrome space.
// stdin: instances.txt. The final checker doesn't need this program or the Pauli derivation.
#include <algorithm>
#include <iostream>
#include <string>
#include <sstream>
#include <vector>
using namespace std;
int n, adj[10], bound;
int dot(int s,int x){return __builtin_parity(s&x);}
struct Basis {
 string name;
 int rank = 0, row[10]={}, flip[10]={}, repr[10]={};
 bool add(int s,int x,int w){
  while (s){
   int i=__builtin_ctz(s);
   if (!row[i]){
    row[i]=s; flip[i]=x; repr[i]=w; rank++;return true;
   }
   s^=row[i]; x^=flip[i]; w^=repr[i];
  }
  return false;
 }
};
vector<Basis> seen;
bool match(const Basis& p,const Basis& q){
 // Build a basis for the intersection and recover the differences of X masks.
 int S[1024]={},D[1024]={},k=1;
 Basis common=p;
 for(int j=0;j<n;j++)if(q.row[j]){
   int s=q.row[j],x=q.flip[j],t=0;
   while(s){
    int i=__builtin_ctz(s);
    if(!common.row[i]){
     common.row[i]=s; common.flip[i]=x;common.repr[i]=t;break;
    }
    s^=common.row[i];x^=common.flip[i];t^=common.repr[i];
   }
   if(!s){
    for(int i=0;i<k;i++){S[k+i]=S[i]^t;D[k+i]=D[i]^x;}
    for(int i=k;i<2*k;i++)if(!dot(S[i],D[i])){
     for(int l=1;l<i;l++)if(!dot(S[l],D[l]) && dot(S[i],D[l]) && dot(S[l],D[i])){
       cout<<p.name<<" "<<q.name<<" "<<S[i]<<" "<<S[l];return true;
     }
    }
    k*=2;
   }
 }
 return false;
}
bool visit(const Basis &b,int i){
 if (i==n){
  if(b.rank==bound){
   for(auto &p:seen)if(match(p,b))return true;
   seen.push_back(b);
  }
  return false;
 }
 for(char c: {'Z','X','Y'}){
  Basis h=b;
  int s=(c!='X'?1<<i:0)^(c!='Z'?adj[i]:0);
  h.add(s,c!='Z'?1<<i:0,s);
  if(h.rank<=bound){
   h.name+=c;
   if(visit(h,i+1))return true;
  }
 }
 return false;
}
int main(){
 string line;
 while(getline(cin,line)){
  istringstream in(line);
  int id;string gap,e;
  in>>id>>n>>gap;
  bound=gap.back()-'0';
  if (bound-1>n/2)continue;
  fill(adj,adj+n,0);
  while(in>>e){int i=e[0]-'0',j=e[1]-'0';adj[i]|=1<<j;adj[j]|=1<<i;}
  seen.clear();
  cout<<id<<" ";
  if(!visit(Basis(),0))cout<<"-";
  cout<<endl;
 }
}
