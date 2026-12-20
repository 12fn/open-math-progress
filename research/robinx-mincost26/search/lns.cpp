// Adaptive neighborhoods of exact cover. Estimate subproblem prices by min-sum diffusion.
#include<bits/stdc++.h>
using namespace std;
constexpr int E=325,H=8125,M=975;
struct Triple{int a[3];};Triple T[H];
int w[H],x[E],inc[E],ans[E],best[E],upper,cap,nstep,old[M],F[M],freeR[M],stackR[M],pos[M],nr;
double reduced[H];
mt19937 g;
vector<int> opts[M];
int ncost[H],lim,discr,temperature;
int score(int*sol){int s=0;for(int i=0;i<E;i++)s+=w[sol[i]];return s;}
void drop(int r){
 int i=pos[r],j=stackR[--nr];stackR[i]=j;pos[j]=i;
 freeR[r]=0;
}
void restore(int r){
 freeR[r]=1;pos[r]=nr;stackR[nr++]=r;
}
inline bool live(int h){auto [a,b,c]=T[h].a;return freeR[a]&freeR[b]&freeR[c];}
bool success;
int globaldiff;
void dfs(int cost,int dif){
 if(++nstep>cap || cost>=upper)return;
 if(!nr){
   upper=cost;copy(inc,inc+E,ans);success=true;
   return;
 }
 int key=INT_MIN,which=-1,relax=0;
 for(int i=nr-1;i>=0;i--){
   int r=stackR[i],l1=100000,l2=100000,k=0;
   for(int h:opts[r])if(live(h)){
     if(!k++)l1=ncost[h];else{l2=ncost[h];break;}
   }
   if(!k)return;
   relax+=l1;
   if(relax>=3*(upper-cost))return;
   // branching on rows whose cheap choices are most restricted
   int priority=l2-l1+(old[r]<0||!live(old[r])?discr:0);
   if(priority>key)key=priority,which=r;
 }
 for(int h:opts[which]){
   if(cost+ncost[h]>=upper||nstep>cap)break;
   if(!live(h))continue;
   int d=dif+(old[which]!=h);
   if(d>lim)continue;
   inc[h/25]=h;
   for(int a:T[h].a)drop(a);
   dfs(cost+ncost[h],d);
   for(int a:T[h].a)restore(a);
 }
}
vector<int> generate(int mode,int k){
 vector<int> rows;
 fill(F,F+M,0);
 if(mode==0){
   while((int)rows.size()<k){
     int r=g()%25;
     if(!F[E+26*r])rows.push_back(r),F[E+26*r]=1;
   }
   for(int j=0;j<E;j++)if(F[E+26*(x[j]%25)])F[j]=1;
 }else if(mode==1){
   while((int)rows.size()<k){
    int t=g()%26;
    if(!F[E+t])rows.push_back(t),F[E+t]=1;
   }
   for(int j=0;j<E;j++)if(F[T[j*25].a[1]]||F[T[j*25].a[2]])F[j]=1;
 }else{
   vector<pair<double,int>> order;
   for(int i=0;i<E;i++)order.push_back({reduced[x[i]]+int(g()%90),i});
   sort(order.rbegin(),order.rend());
   for(int i=0;i<k;i++)F[order[i].second]=1;
 }
 rows.clear();
 for(int j=0;j<E;j++)if(F[j])rows.push_back(j);
 return rows;
}
int main(int argc,char**argv){
 g.seed(atoi(argv[1]));ifstream in("search/input"),prices("search/simple.frac");
 for(int i=0;i<E;i++){
   int a,b,r;in>>a>>b>>r;x[i]=i*25+r;
   for(int j=0;j<25;j++){
    int h=i*25+j;in>>w[h];double z;prices>>z>>reduced[h];
    T[h]={i,E+26*j+a,E+26*j+b};
   }
 }
 if(argc>3){ifstream f(argv[3]); for(int i=0;i<E;i++){f>>x[i];x[i]+=i*25;}}
 int record=score(x);copy(x,x+E,best);
 int last=0;
 for(int it=0;it<50000;it++){
   int mode=g()%10;mode=(mode<7?0:mode<9?1:2);
   int k=(mode==0?5+g()%6:mode==1?4+g()%5:120+g()%100);
   vector<int> rows=generate(mode,k),liveopt;
   int cutoff=75+g()%130;
   fill(freeR,freeR+M,0);nr=0;
   for(int j:rows)for(int a:T[x[j]].a){restore(a);old[a]=x[j];opts[a].clear();}
   for(int j:rows)for(int h=j*25;h<j*25+25;h++)if(live(h) && (h==x[j]||reduced[h]<cutoff)){
      ncost[h]=w[h]*12;
      for(int a:T[h].a)opts[a].push_back(h);
      liveopt.push_back(h);
   }
   // Shift node potentials so the two cheapest variables have small slacks.
   int bonus=g()%16,randomize=g()%4;
   for(int h:liveopt)if(h==old[h/25])ncost[h]-=bonus*12;
   for(int sweep=0;sweep<12;sweep++){
     shuffle(stackR,stackR+nr,g);
     for(int i=0;i<nr;i++){
       int a=stackR[i],p=100000,q=100000;
       for(int h:opts[a]){
         int v=ncost[h];if(v<=p)q=p,p=v;else q=min(q,v);
       }
       int adj=(q==100000?p:(3*p+q)/4);
       for(int h:opts[a])ncost[h]-=adj/2;
     }
   }
   for(int i=0;i<nr;i++){
     int a=stackR[i];pos[a]=i;
     int p=100000;
     for(int h:opts[a])p=min(p,ncost[h]);
     for(int h:opts[a])ncost[h]-=p;
     if(i%3==2){} 
   }
   for(int i=0;i<nr;i++){
     auto &op=opts[stackR[i]];
     sort(op.begin(),op.end(),[](int a,int b){return ncost[a]<ncost[b];});
   }
   cap=2000+g()%6000;lim=325;discr=12*(g()%50);
   copy(x,x+E,inc);upper=0;for(int j:rows)upper+=ncost[x[j]];
   nstep=0;success=false;
   dfs(0,0);
   if(success){
     int changed=0;for(int i=0;i<E;i++)if(ans[i]!=x[i])changed++;
     copy(ans,ans+E,x);
     if(score(x)<record){
       record=score(x);copy(x,x+E,best);
       cerr<<it<<" "<<mode<<" "<<k<<" "<<record<<" "<<changed<<" "<<clock()*1e-6<<endl;
       ofstream o(argv[2]);for(int a:x)o<<a%25<<" ";o<<endl;
       last=it;
     }
   }
   if(it%500==0)cerr<<"# "<<it<<" "<<clock()*1e-6<<endl;
 }
}
