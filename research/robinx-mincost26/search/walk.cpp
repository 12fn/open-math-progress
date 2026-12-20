// Stochastic updates of a partial triangle cover
#include<bits/stdc++.h>
using namespace std;
const int E=325,M=975,H=8126;
int tri[H][3],cost[H],cur[M],holes[M],ix[M],num,best[E],val,record,opts[M][25],cnt[M];
double w[H];
uint64_t state;
inline uint32_t rnd(){state^=state<<13;state^=state>>7;state^=state<<17;return state>>16;}
double uni(){return rnd()*0x1p-32;}
void add(int h){
 for(int j:tri[h]){
  int a=holes[--num];holes[ix[j]]=a;ix[a]=ix[j];cur[j]=h;
 }
 val+=cost[h];
}
void del(int h){
 for(int j:tri[h])holes[num]=j,ix[j]=num++,cur[j]=0;
 val-=cost[h];
}
void reset(){
 num=M; val=0;fill(cur,cur+M,0);
 iota(ix,ix+M,0); iota(holes,holes+M,0);
 for(int h:best)add(h);
}
double ex(double x){if(x>16)return 0.;x=1-x/1024;
 for(int i=0;i<10;i++)x*=x;
 return x;}
int main(int argc,char**argv){
 if(argc<7)return 1; state=atoi(argv[1]);ifstream in("search/input"),prices("search/simple.frac");ifstream start(argv[3]);
 for(int e=0;e<E;e++){
   int a,b,r;in>>a>>b>>r;start>>r;best[e]=e*25+r+1;
   for(int j=0;j<25;j++){
    int h=e*25+j+1;in>>cost[h];double z;prices>>z>>w[h];
    tri[h][0]=e;tri[h][1]=E+26*j+a;tri[h][2]=E+26*j+b;
    for(int f:tri[h])opts[f][cnt[f]++]=h;
   }
 }
 double temp=atof(argv[4]),slope=atof(argv[5]),kick=atof(argv[6]);reset();record=val;
 // select alteration and retile
 double ww[26];int rem1[26],rem2[26];long long hits=0,changes=0;
 int last[E];copy(cur,cur+E,last);
 bool grid=atof(argv[4])==0;
 for(int k=0;k<(grid?8:41);k++){
   reset();if(grid){temp=20+8*(k/8);slope=6.+(k%8)*.6;}double P=slope*temp;hits=changes=0;
   double energy=0,vavg=0,havg=0;int hmax=0;
   for(int i=0;i<(grid?300000:600000);i++){
     double T=temp;
     if(!num){
       hits++;
       if(!equal(last,last+E,cur))changes++,copy(cur,cur+E,last);
       if(val<record){
         copy(cur,cur+E,best);record=val;
         cerr<<k<<" "<<i<<" "<<val<<" "<<clock()*1e-6<<endl;
         ofstream f(argv[2]);for(int h:best)f<<(h-1)%25<<" ";f<<endl;
       }
       del(cur[rnd()%E]);P=slope*temp-kick*temp;
     }
     int r=holes[rnd()%num];
     double low=1e100;
     for(int j=0;j<25;j++){
       int h=opts[r][j];auto [a,b,c]=tri[h];
       int x=cur[r==a?b:a],y=cur[r==c?b:c];
       rem1[j]=x;rem2[j]=y;
       double d=w[h]-w[x]-w[y]+P*((x!=0)+(y!=0)-1);
       ww[j]=d;low=min(low,d);
     }
     double total=0;
     for(int j=0;j<25;j++)total+=(ww[j]=ex((ww[j]-low)/T));
     int j=0;double t=total*uni();while(j<24 && (t-=ww[j])>0)j++;
     if(rem1[j])del(rem1[j]);if(rem2[j])del(rem2[j]);add(opts[r][j]);
     if(num>0)P+=(slope*T-P)*.05;
     if(i%100==0)energy+=val+num*50./3,havg+=num/3,hmax=max(hmax,num/3);
   }
   cerr<<"# "<<k<<" "<<temp<<" "<<slope<<" "<<val<<" "<<energy/(grid?3000:6000)<<" holes "<<havg/(grid?3000:6000)<<" max "<<hmax<<" hits "<<hits<<" changes "<<changes<<" "<<clock()*1e-6<<endl;
 }
}
