#define main original
#include "walk.cpp"
#undef main
struct Sample{
 int sc;
 array<int,E> a;
 bool operator<(const Sample&o)const{return sc<o.sc;}
};
vector<Sample> pool[25];
int val;
void insert(int v){add(v);val+=w[v];}
void eraseGame(int v){del(v);val-=w[v];}
int main(int argc,char**argv){
 input();state=atoi(argv[1]);int steps=atoi(argv[2]);string name=argv[3];
 center(atof(argv[4]));
 for(int h=0;h<H;h++)p[h]=V,pos[h]=h,holes[h]=h;
 cnt=H;
 int best=99999,pen=300,l=atoi(argv[5]),noise=atoi(argv[6]),nsol=0,base=atoi(argv[7]),life=atoi(argv[8]),cycle=atoi(argv[9]);
 int last=0,stale=0,added=0,nb=64;
 for(int it=1;it<=steps;it++){
  int missing=cnt/3;
  if(missing<=20){
   auto &P=pool[missing];
   if(P.size()<nb||P.back().sc>val){
    auto u=lower_bound(P.begin(),P.end(),Sample{val});
    if(u==P.end()||u->sc!=val){
     Sample s;s.sc=val;copy(p,p+E,s.a.begin());
     P.insert(u,s);if(P.size()>nb)P.pop_back();added++;
    }
   }
  }
  if(!cnt){
   nsol++;int t=0;
   for(int i=0;i<E;i++)t+=c[p[i]],S[i]=p[i]/E;
   if(t<best){
    best=t;cerr<<"improved "<<it<<" "<<best<<" "<<pen/4<<" "<<nsol<<endl;emit(name+".xml",S);
   }
  }
  if(!cnt||it-last>life){
   int h=1+rnd()%12;
   if(rnd()%10==0)h=0;
   while(h<=20&&pool[h].empty())h++;
   if(h<=20){
    for(int i=0;i<E;i++)if(p[i]!=V)eraseGame(p[i]);
    auto &P=pool[h];
    int k=rnd()%P.size(),j=rnd()%(k+1);
    for(int a:P[j].a)if(a!=V)insert(a);
   }
   if(!cnt){
    int perturb=2+rnd()%13;
    for(int i=0;i<perturb;i++){
     int a=p[rnd()%E];
     if(a!=V){tab[a]=it+6;eraseGame(a);}
    }
   }
   last=it;pen=base/2+rnd()%base;
   if(++stale==cycle){
    for(auto &P:pool)P.clear();stale=0;
   }
  }
  if(it%100==0)pen=min(2*base,pen+7);
  if(it%10000000==0){
   cerr<<"step "<<it<<" sol "<<nsol<<" new "<<added<<" reduced";
   for(int i=0;i<=12;i++)cerr<<" "<<(pool[i].empty()?0:pool[i].front().sc/4);
   cerr<<endl;
  }
  int h=holes[rnd()%cnt],v=-1,score=INT_MAX;
  for(int a:g[h]){
   int i=p[inc[a][0]],j=p[inc[a][1]],k=p[inc[a][2]];
   int b=(i!=V)+(j!=V)+(k!=V);
   int d=w[a]-w[i]-w[j]-w[k]+pen*b+int((uint64_t(rnd())*noise)>>32);
   if(tab[a]>it)d+=1000;
   if(d<score)v=a,score=d;
  }
  for(int i:inc[v])if(p[i]!=V){
   int old=p[i];tab[old]=it+1+rnd()%l;eraseGame(old);
  }
  insert(v);
 }
}
