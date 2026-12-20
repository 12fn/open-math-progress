#include <bits/stdc++.h>
using namespace std;
constexpr int N=4096, M=8*N;
int W,w;
struct Tile { int pos[6]; int blocking=0; };
Tile ts[M];
vector<int> by[N],inter[M],ans;
int cnt[N],cov[N],n=0,bias[N];
long long nodes=0,limit;
int best=0;
int flip=0,style=0;
mt19937 rng;
int ranking[N];vector<int> order;
bool solve(int rem){
 if(!rem) return true;
 if(++nodes>=limit)return false;
 if((int)ans.size()>best)best=ans.size();
 int low=INT_MAX,u=-1;
 for(int p:order)if(!cov[p]){
   int score=cnt[p]*1000000+bias[p];
   if(score<low){u=p;low=score;if(cnt[u]<=1)break;}
 }
 for(int i:by[u]) if(!ts[i].blocking){
   bool ok=true;
   for(int p:ts[i].pos) cov[p]++;
   for(int j:inter[i]) if(ts[j].blocking++==0){
     for(int p:ts[j].pos) if(!--cnt[p]&&!cov[p]) ok=false;
   }
   if(ok){
     ans.push_back(i);
     if(solve(rem-6))return true;
     ans.pop_back();
   }
   for(int j:inter[i]) if(!--ts[j].blocking)for(int p:ts[j].pos)++cnt[p];
   for(int p:ts[i].pos) cov[p]--;
   if(nodes>=limit)break;
 }
 return false;
}
bool in(int x,int y){return x>=0&&y>=0&&x<W&&y<W&&(x<w||y<w);}
int main(int argc,char**argv){
 if(argc!=6)return 2;
 w=atoi(argv[1]);W=atoi(argv[2]);limit=atoll(argv[3]);int seed=atoi(argv[4]);style=atoi(argv[5]);rng.seed(seed);
 if(w<=0||w>=W||W>=64)return 2;
 for(int x=0;x<W;x++)for(int y=0;y<W;y++)if(in(x,y)){
   int p=y*W+x;order.push_back(p);
   bias[p]=(style==0?x+y:style==1?-x-y:style==2?-x:style==3?-max(x,y):style==4?min(x,y):style==5?x-y:0)*1000+rng()%100;
   for(int a:{0,1})for(int d:{1,-1})for(int t:{1,3}){
     bool ok=true;
     for(int k=0;k<6;k++){
       int s=k==5?t:k,b=k==5?d:0;
       int X=x+(a?b:s),Y=y+(a?s:b);
       ts[n].pos[k]=X+W*Y;ok&=in(X,Y);
     }
     if(ok){for(int q:ts[n].pos) by[q].push_back(n);n++;}
   }
 }
 sort(order.begin(),order.end(),[](int i,int j){return bias[i]<bias[j];});
 for(int p:order){shuffle(by[p].begin(),by[p].end(),rng);cnt[p]=by[p].size();}
 for(int i=0;i<n;i++){
   auto &v=inter[i];for(int p:ts[i].pos) v.insert(v.end(),by[p].begin(),by[p].end());
   sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 }
 bool ret=solve(order.size());
 cerr<<w<<" "<<W<<" "<<seed<<" "<<style<<" "<<(ret?"YES":nodes>=limit?"?":"NO")<<" "<<nodes<<" "<<best<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 if(ret){
    cout<<W<<" "<<w<<endl;
    for(int i:ans){for(int p:ts[i].pos) cout<<p%W<<" "<<p/W<<" ";cout<<endl;}
 }
}
