// Untrusted generation of vertex potentials for the two transfer graphs.
// Input from edges.c. Digits here are in audit order until writeTable.
#include "graph.hpp"
int reorder(int a){
 int b=0,m=1;
 for(int i=0;i<6;i++,m*=q,a/=q)b+=m*leanDigit(a%q);
 return b;
}
void writeTable(string name, vector<int> &v,int width,int P){
 vector<char> data((width*n+7)/8);
 cerr<<name<<" range "<<*min_element(v.begin(),v.end())<<" "<<*max_element(v.begin(),v.end())<<endl;
 for(int i=0;i<n;i++){
  int a=reorder(i);assert(v[i]>=0&&v[i]<=P);
  for(int j=width*a+v[i];j<width*(a+1);j++)data[j/8]|=1<<(j%8);
 }
 ofstream("data/"+name,ios::binary).write(data.data(),data.size());
}
int main(int argc,char**argv){
 readEdges(argv[1]);
 vector<string> anchors=k==2?vector<string>{"444010","124210"}:
   vector<string>{"436251","635241","436211","362511","425321","665241","635211","526321"};
 vector<char> skip(n);
 for(auto s:anchors){
  int p[]={1,2,3};
  do{
   string r=s;
   for(char &c:r)if(c!='0')c='0'+p[(c-'1')%k]+(c>'0'+k?k:0);
   int b=parse(r);for(int j=0;j<6;j++,b=rho(b))skip[b]=1;
  }while(next_permutation(p,p+k));
 }
 vector<int> f(n);
 int u=k==2?7:3, delta=k==2?37:20;
 for(int i=0;;i++){
  assert(i<100);auto v=f;
  for(auto [a,b,c]:edges)if(!skip[a])f[b]=min(f[b],v[a]+u*c-delta);
  if(f==v)break;
 }
 int L=*min_element(f.begin(),f.end());
 for(int &x:f)x-=L;
 writeTable("outside"+to_string(k),f,k==2?100:42,k==2?15:5);
 for(int i=0;i<(int)anchors.size();i++){
  int s=parse(anchors[i]),m=k==2?8:10;
  // Distances above 6 need not be distinguished for k=3.
  vector<vector<int>> d(m,vector<int>(n,k==2?1000:6));
  d[0][s]=(k==2?12:0);
  for(int j=0;;j++){
   assert(j<100);
   bool changed=false;
   for(int r=0;r<m;r++){
    auto &l=d[r],&v=d[r+1==m?(k==2?0:4):r+1];
    for(auto [a,b,c]:edges){
     int x=l[a]+(k==2?4*c-21:c-6);
     if(x<v[b])v[b]=x,changed=true;
    }
   }
   if(!changed)break;
  }
  for(int r=0;r<m;r++){
   writeTable("d"+to_string(k)+to_string(i)+to_string(r),d[r],k==2?100:19,k==2?51:6);
   cerr<<"  target "<<d[r][rho(s)]<<endl;
  }
 }
}
