#define main original
#include "walk.cpp"
#undef main
struct Sample{int sc;array<int,E> a;};
int main(int argc,char**argv){
 input();state=atoi(argv[1]);int steps=atoi(argv[2]);string name=argv[3];
 center(atof(argv[4]));
 for(int h=0;h<H;h++)p[h]=V,pos[h]=h,holes[h]=h;
 cnt=H;
 int best=99999,pen=300,l=atoi(argv[5]),noise=atoi(argv[6]),nsol=0,base=atoi(argv[7]);
 vector<Sample> pool;
 int last=0, freq[V+1]={},inertia=atoi(argv[8]),randomize=0;
 double factor=atof(argv[9]);
 for(int v=0;v<V;v++)w[v]=lround(4*pow(price[v]/32.,factor)*32);
 for(int it=1;it<=steps;it++){
  if(!cnt){
   nsol++;int t=0;
   for(int i=0;i<E;i++)t+=c[p[i]],S[i]=p[i]/E;
   if(t<best){best=t;cerr<<"improved "<<it<<" "<<best<<" "<<pen/4<<" "<<nsol<<endl;emit(name+".xml",S);}
   bool dup=false;
   for(auto &s:pool)if(s.sc==t)dup=true;
   if(!dup){
    Sample s;s.sc=t;copy(p,p+E,s.a.begin());
    for(int v:s.a)freq[v]++;pool.push_back(s);sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.sc<b.sc;});
    if(pool.size()>40){for(int v:pool.back().a)freq[v]--;pool.pop_back();}
   }
  }
  if(!cnt||it-last>30000){
   if(!pool.empty()&&rnd()%4){
    for(int i=0;i<E;i++)if(p[i]!=V)del(p[i]);
    int j=rnd()%pool.size();j=rnd()%(j+1);
    for(int a:pool[j].a)add(a);
    int perturb=2+rnd()%17;
    for(int i=0;i<perturb;i++){
     int a=p[rnd()%E];if(a!=V){tab[a]=it+10;del(a);}
    }
   }else if(!cnt)for(int i=0;i<8;i++){
    int a=p[rnd()%E];if(a!=V){tab[a]=it+10;del(a);}
   }
   randomize=rnd()%3;last=it;pen=base/2+rnd()%(base/2);
  }
  if(it%100==0)pen=min(5*base/2,pen+5);
  if(it%100000000==0){pool.clear();fill(freq,freq+V,0);}
  if(it%10000000==0)cerr<<"step "<<it<<" nsol "<<nsol<<" worst "<<(pool.empty()?0:pool.back().sc)<<endl;
  int h=holes[rnd()%cnt],v=-1,score=INT_MAX;
  for(int a:g[h]){
   int i=p[inc[a][0]],j=p[inc[a][1]],k=p[inc[a][2]];
   int b=(i!=V)+(j!=V)+(k!=V);
   int d=w[a]-w[i]-w[j]-w[k]+pen*b+int((uint64_t(rnd())*noise)>>32);
   d+=(freq[i]+freq[j]+freq[k]-freq[a])*inertia*randomize/80;
   if(tab[a]>it)d+=1000;
   if(d<score)v=a,score=d;
  }
  for(int i:inc[v])if(p[i]!=V){
   int old=p[i];tab[old]=it+1+rnd()%l;del(old);
  }
  add(v);
 }
}
