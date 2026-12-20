#include "game.h"
uint64_t state;
inline unsigned rnd(){state^=state<<13;state^=state>>7;state^=state<<17;return state>>16;}
int w[V+1],p[H],holes[H],pos[H],cnt,tab[V+1],g[H][23],gn[H],S[E];
void add(int v){
 for(int h:inc[v]){
  assert(p[h]==V);
  p[h]=v;int t=holes[--cnt];holes[pos[h]]=t;pos[t]=pos[h];
 }
}
void del(int v){
 for(int h:inc[v])p[h]=V,pos[h]=cnt,holes[cnt++]=h;
}
double price[V];
void center(double temp){
 for(int j=0;j<V;j++){
  price[j]=c[j];for(int h:inc[j])g[h][gn[h]++]=j;
 }
 for(int it=0;it<150;it++)for(int i=0;i<H;i++){
  double s=0;for(int v:g[i])s+=exp(-price[v]/temp);
  double q=temp*log(s);for(int v:g[i])price[v]+=q;
 }
 for(int j=0;j<V;j++)w[j]=round(price[j]*4);
}
int main(int argc,char**argv){
 input();state=atoi(argv[1]);int steps=atoi(argv[2]);string name=argv[3];
 center(atof(argv[4]));
 for(int h=0;h<H;h++)p[h]=V,pos[h]=h,holes[h]=h;
 cnt=H;
 int best=99999,pen=250,l=atoi(argv[5]),noise=atoi(argv[6]),low=99999;
 for(int it=1;it<=steps;it++){
  if(!cnt){
   int t=0;
   for(int i=0;i<E;i++)t+=c[p[i]],S[i]=p[i]/E;
   if(t<best){best=t;cerr<<"improved "<<it<<" "<<best<<" "<<pen/4<<endl;emit(name+".xml",S);}
   del(p[rnd()%E]);pen=max(220,pen-50);
  }
  if(it%100==0){
   pen=clamp(pen+(cnt>9?6:-4),100,1500);
  }
  if(it%1000000==0){
   int t=0;for(int h=0;h<E;h++)t+=w[p[h]];
   cerr<<"step "<<it<<" holes "<<cnt/3<<" best "<<low/3<<" pen "<<pen/4<<" reduced "<<t/4<<endl;
   low=cnt;
  }
  low=min(low,cnt);
  int h=holes[rnd()%cnt],v=-1,score=INT_MAX;
  for(int a:g[h]){
   int i=p[inc[a][0]],j=p[inc[a][1]],k=p[inc[a][2]];
   int b=(i!=V)+(j!=V)+(k!=V);
   int d=w[a]-w[i]-w[j]-w[k]+pen*b+int((uint64_t(rnd())*noise)>>32);
   if(tab[a]>it&&b)d+=1000;
   if(d<score)v=a,score=d;
  }
  for(int i:inc[v])if(p[i]!=V){
   int old=p[i];tab[old]=it+1+rnd()%l;del(old);
  }
  add(v);
 }
 return 0;
}
