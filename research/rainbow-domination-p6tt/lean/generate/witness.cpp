#include "graph.hpp"
int f(int t){
 if(k==2)return t==3?18:5*t+1+t/8+(t+5)/8;
 return t==3?22:6*t+(t%6==3?6:t%2==0?3:0);
}
string show(int a){
 string s;for(int i=0;i<6;i++,a/=q)s+='0'+leanDigit(a%q);
 return s;
}
int main(int argc,char**argv){
 readEdges(argv[1]);
 if(k==3){
  vector<vector<pair<int,int>>> out(n),in(n);
  vector<int> end(n,1000);
  for(auto [a,b,c]:edges)out[a].push_back({b,c}),in[b].push_back({a,c});
  bool found=false;
  for(int s=0;s<n&&!found;s++){
   for(auto [b,c]:in[rho(s)])end[b]=c;
   for(auto [a,c]:out[s]){
    for(auto [b,d]:out[a])if(end[b]+c+d==22){
     cout<<"T 3 "<<show(s)<<" "<<show(a)<<" "<<c<<" "<<show(b)<<" "<<d<<" "<<show(rho(s))<<" "<<end[b]<<endl;
     found=true;break;
    }
    if(found)break;
   }
   for(auto [b,c]:in[rho(s)])end[b]=1000;
  }
 }
 int p=k==2?8:6;
 for(int i=2;i<argc;i++){
  int s=parse(argv[i]);int maxT=p+3;
  vector<vector<int>> pre(maxT+1,vector<int>(n,-1)),d(maxT+1,vector<int>(n,1000));
  d[0][s]=0;
  for(int t=1;t<=maxT;t++){
   auto &u=d[t-1], &v=d[t], &bck=pre[t];
   for(auto [a,b,c]:edges)if(v[b]>u[a]+c)v[b]=u[a]+c,bck[b]=a;
   auto out=[&](int b,string type){
    vector<pair<int,int>> w;
    for(int j=t;j>0;j--){
     int a=pre[j][b];w.emplace_back(b,d[j][b]-d[j-1][a]);b=a;
    }
    reverse(w.begin(),w.end());
    cout<<type<<" "<<t<<" "<<show(s);
    for(auto [a,c]:w)cout<<" "<<show(a)<<" "<<c;
    cout<<endl;
   };
   if(t>=2&&v[rho(s)]==f(t))out(rho(s),"T");
   if(t==p&&v[s]==(k==2?42:36))out(s,"P");
  }
 }
}
