#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include <numeric>
#include <map>
#include <cassert>
using namespace std;
using T = array<int,3>;
using Q = array<int,4>;
using B=unsigned long long;
constexpr int P=300, MX=10000;
int idx(B x){return __builtin_ctzll(x);}
struct Opt{ B mask; Q row; };
struct Search{
 int r,h,t,v,k,lo,hi,u,X,Y,mode,rad,lim,cap;
 vector<int> D,req,opt,jlist;
 vector<Opt> rows[64],res;
 int pos[MX],used[MX],large[MX];
 vector<T> labels;
 T row(int j){
     int l=(j+u+mode%2)%(2*u+1),m=3*u-j-l;
     int x=X+(mode/2==2?m:j),y=Y+(mode/2==1?m:l);
     return {x,y,x+y};
 }
 bool rec(B pool){
     if(!pool)return true;
     if(--cap<0)return false;
     int best=999,pick=-1;
     for(B a=pool;a;a&=a-1){
         int i=idx(a),n=0;
         for(auto &o:rows[i])if(!(o.mask&~pool))n++;
         if(!n)return false;
         if(n<best)best=n,pick=i;
     }
     for(auto &o:rows[pick])if(!(o.mask&~pool)){
         if(rec(pool^o.mask)){
             res.push_back(o);return true;
         }
         if(cap<0)return false;
     }
     return false;
 }
 void search(int budget){
    int n=D.size();assert(n<=21);
    for(int i=0;i<n;i++)pos[D[i]]=i+1;
    labels.clear();
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int x=D[i],y=D[j],z=min(x+y,v-x-y);
        if(z>=k&&z>=max(x,y)&&pos[z])labels.push_back({x,y,z});
    }
    int degrees[MX];for(int i:D)degrees[i]=0;
    for(auto a:labels)for(int i:a)degrees[i]++;
    for(int i:D)if(!degrees[i]){for(int x:D)pos[x]=0;return;}
    int mask=0;
    for(int rem=0;rem<3;rem++){ if(n==16 && rem!=(r==15?1+h:1))continue;
        for(int i=0;i<3*n;i++)rows[i].clear();
        for(auto [x,y,z]:labels){
            for(int b=0;b<2;b++){
                if(b==1&&x==y)break;
                if(b==1)swap(x,y);
                for(int c=0;c<3;c++){
                    auto id=[&](int q,int p){return 3*(pos[q]-1)+(c+p+((p+150)/300)*rem)%3;};
                    B a=(1ULL<<id(x,0))|(1ULL<<id(y,x))|(1ULL<<id(z,x+y==z?0:x+y));
                    if(__builtin_popcountll(a)!=3)continue;
                    for(B m=a;m;m&=m-1)rows[idx(m)].push_back({a,{x,y,z,c}});
                }
            }
        }
        cap=budget;res.clear();
        if(rec((1ULL<<(3*n))-1))mask|=1<<rem;
    }
    if(mask){
        cout<<r<<" "<<h<<" "<<mask<<" "<<u-t<<" "<<X-t<<" "<<Y-3*t<<" "<<mode<<" :";
        for(int j:jlist)cout<<" "<<j;
        cout<<endl;
    }
    for(int x:D)pos[x]=0;
 }
 void expand(int j,int b,int budget){
    if(!b){search(budget);return;}
    for(int i=j;i+b<=int(opt.size());i++){
        jlist.push_back(opt[i]);
        for(int x:row(opt[i]))D.push_back(x);
        expand(i+1,b-1,budget);
        D.resize(D.size()-3);jlist.pop_back();
    }
 }
 void run(int R,int H,int N,int radius,int U,int A,int C,int M,int budget){
    r=R;h=H;t=2*P+h;v=18*t+r;k=(5*v+19)/18;lo=t+1;hi=v/2-2*t;
    u=t+U;X=lo+A;Y=k-X-u+C;mode=M;rad=radius;
    D.clear();jlist.clear();opt.clear();
    for(int i=lo;i<=hi;i++)used[i]=0;
    for(int j=0;j<=2*u;j++){
       auto a=row(j);auto [x,y,z]=a;
       if(x<lo||x>=y||y>=k||z<k||z>hi||used[x]||used[y]||used[z]){
           jlist.push_back(j);continue;
       }
       for(int i:a)used[i]=1;
       if(min(j%P,P-j%P)<=rad)opt.push_back(j);
    }
    for(int i=lo;i<=hi;i++)if(!used[i])D.push_back(i);
    if(int(D.size())<=N)expand(0,(N-D.size())/3,budget);
 }
};
Search s;
int main(int argc,char**argv){
    if(argc!=6)return 1;
    int r=atoi(argv[1]),h=atoi(argv[2]),n=atoi(argv[3]),radius=atoi(argv[4]),budget=atoi(argv[5]);
    if((r!=9&&r!=15)||(h!=0&&h!=1)||(n!=13&&n!=16))return 1;
    for(int N=(n==13?4:16);N<=n;N+=3){
        for(int l=0;l<=3;l++)
        for(int U:{0,1,-1})for(int A:{0,1,-1,2,-2})for(int C:{0,1,-1,2,-2}){
          if(n==16 && U)continue;
          if(abs(U)+abs(A)+abs(C)!=l)continue;
          for(int M=0;M<6;M++){
            s.run(r,h,N,radius,U,A,C,M,budget);
          }
        }
    }
}
