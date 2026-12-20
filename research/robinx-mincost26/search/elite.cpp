// Stochastic walk on partial triangle packings, with restarts at good states.
#include <bits/stdc++.h>
using namespace std;
const int E=325,M=975,H=8126;
int tri[H][3],cost[H],cur[M],holes[M],ix[M],num,best[E],val,record,opts[M][25],cnt[M];
double w[H],energy;
uint64_t state;
inline uint32_t rnd(){state^=state<<13;state^=state>>7;state^=state<<17;return state>>16;}
double uni(){return rnd()*0x1p-32;}
void add(int h){
 for(int j:tri[h]){
  int a=holes[--num];holes[ix[j]]=a;ix[a]=ix[j];cur[j]=h;
 }
 val+=cost[h];energy+=w[h];
}
void del(int h){
 for(int j:tri[h])holes[num]=j,ix[j]=num++,cur[j]=0;
 val-=cost[h];energy-=w[h];
}
void reset(const int *seed){
 num=M; val=0;energy=0;fill(cur,cur+M,0);
 iota(ix,ix+M,0); iota(holes,holes+M,0);
 if(seed)for(int i=0;i<E;i++)if(seed[i])add(seed[i]);
}
double ex(double x){if(x>17)return 0.;x=1-x/2048;
 for(int i=0;i<11;i++)x*=x;
 return x;}
void update(int r0,int r1,double P,double T){
 double ww[50];int rem1[50],rem2[50],hs[50];
 int size=(r0==r1?25:50);
 double low=1e100;
 for(int j=0;j<size;j++){
   int r=j<25?r0:r1;int h=hs[j]=opts[r][j<25?j:j-25];auto [a,b,c]=tri[h];
   int x=cur[r==a?b:a],y=cur[r==c?b:c];
   rem1[j]=x;rem2[j]=y;
   double d=w[h]-w[x]-w[y]+P*((x!=0)+(y!=0)-1);
   ww[j]=d;low=min(low,d);
 }
 double total=0;
 for(int j=0;j<size;j++)total+=(ww[j]=ex((ww[j]-low)/T));
 int j=0;double t=total*uni();while(j<size-1 && (t-=ww[j])>0)j++;
 if(rem1[j])del(rem1[j]);if(rem2[j])del(rem2[j]);add(hs[j]);
}
int elite[10][E];
double score[10];
int main(int argc,char**argv){
 if(argc<6)return 1;
 state=atoi(argv[1]);ifstream in("search/input"),prices("search/simple.frac");ifstream start(argv[3]);
 for(int e=0;e<E;e++){
   int a,b,r;in>>a>>b>>r;start>>r;best[e]=e*25+r+1;
   for(int j=0;j<25;j++){
    int h=e*25+j+1;in>>cost[h];double z;prices>>z>>w[h];
    tri[h][0]=e;tri[h][1]=E+26*j+a;tri[h][2]=E+26*j+b;
    for(int f:tri[h])opts[f][cnt[f]++]=h;
   }
 }
 reset(best);record=val;
 double temp=atof(argv[4]),freq=atof(argv[5]);
 for(int k=0;k<(argc>6?atoi(argv[6]):500);k++){
   fill(score,score+10,1.e9);
   reset(k%4==0?best:nullptr);
   for(int block=0;block<45;block++){
     int id=-1;
     if(block && uni()<.64){
       double mn=1.e9;
       for(int h=0;h<=7;h++){
         if(score[h]>1.e8)continue;
         double v=score[h]+h*130+uni()*230;
         if(v<mn)mn=v,id=h;
       }
       if(id>=0)reset(elite[id]);
     }
     double T=temp*(.78+.45*uni());
     double P=(155+(T-13)*3+50*(uni()-.5));
     if(id>=0&&uni()<.5)for(int j=0;j<25;j++)if(int h=cur[rnd()%E])del(h);
     for(int i=0;i<60000;i++){
       int holesCount=num/3;
       if(holesCount<10 && score[holesCount]>energy+.01){
         score[holesCount]=energy;copy(cur,cur+E,elite[holesCount]);
       }
       if(num==0){
         if(val<record){
           copy(cur,cur+E,best);record=val;
           cerr<<k<<" "<<block<<" "<<val<<" "<<clock()*1e-6<<endl;
           ofstream f(argv[2]);for(int h:best)f<<(h-1)%25<<" ";f<<endl;
         }
         del(cur[rnd()%E]);
       }
       int r=holes[rnd()%num],s=uni()<freq?holes[rnd()%num]:r;
       double penalty=P;
       if(holesCount==0)penalty=T*3;
       update(r,s,penalty,T);
     }
   }
   cerr<<"# "<<k<<" ";for(int h=0;h<7;h++)cerr<<int(score[h]+10490)<<" ";cerr<<clock()*1e-6<<endl;
 }
}
