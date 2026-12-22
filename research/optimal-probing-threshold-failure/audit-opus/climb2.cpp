// Two-state hill climb with probing required: score = min(margin, probe advantage, scaled by age 1).
// usage: climb2 seconds seed alphaMax delta Bmax  (every channel transition probability kept >= delta)
#define LIB
#include "search.cpp"
D score(Par&q,Res&best,int TM){ // re-run solve on each (E,T,H) via its best margin; solve() returns only the top margin,
  best=solve(q,TM,20);return min(best.v,best.root)/best.T;}
int main(int c,char**v){D sec=atof(v[1]);rg.seed(atoi(v[2]));D am=atof(v[3]),del=atof(v[4]);int BM=atoi(v[5]);D t0=time(0),top=-1e9;long n=0,ok=0;
  auto fix=[&](Par&q){q.a=min(q.a,am);for(int i=0;i<2;i++){D x=min(1-del,max(del,q.P[i][1]));q.P[i][1]=x;q.P[i][0]=1-x;}};
  while(time(0)-t0<sec){Par q=rnd(2);if(q.B>BM)continue;if(U()<.7){D e=del+.1*U()*U();q.P={{1-e,e},{del+.1*U()*U(),0}};q.P[1][0]=q.P[1][0];q.P[1][1]=1-q.P[1][0];}
    fix(q);Res r;D s=score(q,r,30);n++;
    for(int k=0,f=0;k<600&&f<120&&time(0)-t0<sec;k++){Par z=mut(q);fix(z);Res y;D w=score(z,y,30);n++;if(w>s)s=w,q=z,r=y,f=0;else f++;if(k==150&&s<-.05)break;}
    if(s>1e-6)ok++;if(s>top){top=s;printf("score %.3e ",s);pr(q,r);}}
  printf("%ld evals, %ld successful climbs, top %.3e\n",n,ok,top);}
