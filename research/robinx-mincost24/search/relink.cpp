#define main original
#include "walk.cpp"
#undef main
struct Sample{
 int sc;
 array<int,E> a;
 bool operator<(const Sample&o)const{return sc<o.sc;}
};
int pref[V+1],freq[V+1],costNow;
int main(int argc,char**argv){
 input();state=atoi(argv[1]);int steps=atoi(argv[2]);string name=argv[3];
 center(atof(argv[4]));
 for(int h=0;h<H;h++)p[h]=V,pos[h]=h,holes[h]=h;
 cnt=H;
 int best=99999,pen=300,l=atoi(argv[5]),noise=atoi(argv[6]),nsol=0,base=atoi(argv[7]),bonus=atoi(argv[8]),life=atoi(argv[9]),cycle=atoi(argv[10]);
 vector<Sample> pool;
 int last=0,stale=0,dups=0,miss=0,tpen=0,decay=0;
 for(int it=1;it<=steps;it++){
  if(!cnt){
   nsol++;int t=0;
   for(int i=0;i<E;i++)t+=c[p[i]],S[i]=p[i]/E;
   if(t<best){
    best=t;cerr<<"improved "<<it<<" "<<best<<" "<<pen/4<<" "<<nsol<<endl;emit(name+".xml",S);
   }
   bool dup=false;
   for(auto &s:pool)if(s.sc==t)dup=true;
   dups+=dup;
   if(!dup&&(pool.size()<64||t<pool.back().sc)){
    Sample s;s.sc=t;copy(p,p+E,s.a.begin());
    for(int a:s.a)freq[a]++;
    pool.insert(lower_bound(pool.begin(),pool.end(),s),s);
    if(pool.size()>64){for(int a:pool.back().a)freq[a]--;pool.pop_back();}
   }
  }
  if(!cnt||it-last>life){
   miss+=cnt>0;
   if(!pool.empty()){
    for(int i=0;i<E;i++)if(p[i]!=V)del(p[i]);
    int k=rnd()%pool.size(),j=rnd()%(k+1);
    for(int a:pool[j].a)add(a);
    int perturb=2+rnd()%13;
    for(int i=0;i<perturb;i++){
     int a=p[rnd()%E];
     for(int t=0;t<3;t++){int b=p[rnd()%E];if(w[b]>w[a])a=b;}
     if(a!=V){tab[a]=it+6;del(a);}
    }
    int bias=bonus/2+rnd()%(bonus+1);
    if(rnd()%5==0)bias=0;
    for(int e=0;e<E;e++){
     for(int v=e;v<V;v+=E)pref[v]=0;
     pref[pool[j].a[e]]=bias;
     pref[pool[k].a[e]]+=bias;
    }
   }
   last=it;pen=base/2+rnd()%base;decay=rnd()%4;
   if(++stale==cycle){
    pool.clear();stale=0;
    fill(pref,pref+V,0);fill(freq,freq+V,0);
   }
  }
  if(it%100==0)pen=min(base*2,pen+4);
  if(it%10000000==0)cerr<<"step "<<it<<" sol "<<nsol<<" dup "<<dups<<" miss "<<miss<<" pool "<<(pool.empty()?0:pool.front().sc)<<" "<<(pool.empty()?0:pool.back().sc)<<endl;
  int h=holes[rnd()%cnt],v=-1,score=INT_MAX;
  for(int a:g[h]){
   int i=p[inc[a][0]],j=p[inc[a][1]],k=p[inc[a][2]];
   int b=(i!=V)+(j!=V)+(k!=V);
   int d=w[a]-w[i]-w[j]-w[k]+pen*b+int((uint64_t(rnd())*noise)>>32);
   d+=pref[i]+pref[j]+pref[k]-pref[a];
   if(tab[a]>it&&b)d+=1000;
   if(d<score)v=a,score=d;
  }
  for(int i:inc[v])if(p[i]!=V){
   int old=p[i];tab[old]=it+1+rnd()%l;del(old);
  }
  add(v);
 }
}
