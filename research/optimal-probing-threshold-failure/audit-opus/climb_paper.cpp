// Climb with the paper's own numerical set-up: p=(0.9,0.4), symmetric switching probability d, Bernoulli(lam) unit arrivals.
// usage: climb_paper seconds seed d alphaMax Bmax freeB(0: Ep=Es=1)
#define LIB
#include "search.cpp"
int main(int c,char**v){D sec=atof(v[1]);rg.seed(atoi(v[2]));D d=atof(v[3]),am=atof(v[4]);int BM=atoi(v[5]),fr=atoi(v[6]);D t0=time(0),top=-1e9;long n=0;
  auto fix=[&](Par&q){q.a=min(q.a,am);q.p={.9,.4};q.P={{1-d,d},{d,1-d}};};
  while(time(0)-t0<sec){Par q=rnd(2);if(!fr)q.Ep=q.Es=1;q.B=q.Ep+q.Es+I(0,BM-q.Ep-q.Es);q.arr={0,1};q.arr[1]=U()<.5?1:U();q.arr[0]=1-q.arr[1];fix(q);
    int TM=q.a>.85?70:40;auto S=[&](const Par&z,Res&y){y=solve(z,TM,20);return min(y.v,y.root);};
    Res r;D s=S(q,r);n++;
    for(int k=0,f=0;k<300&&f<60&&time(0)-t0<sec;k++){Par z=mut(q);fix(z);Res y;D w=S(z,y);n++;if(w>s)s=w,q=z,r=y,f=0;else f++;}
    if(s>top){top=s;printf("score %.3e ",s);pr(q,r);}}
  printf("d=%g %ld evals top %.3e\n",d,n,top);}
