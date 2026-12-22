// Average-cost climb (alpha = 1, relative value iteration, age frozen at 45). usage: climb_avg m seconds seed delta
#define LIB
#include "search.cpp"
int main(int c,char**v){int m=atoi(v[1]);D sec=atof(v[2]);rg.seed(atoi(v[3]));D del=atof(v[4]);D t0=time(0),top=-1e9;long n=0;
  auto fix=[&](Par&q){q.a=1;q.h12=min(.98,max(.02,q.h12));q.h21=min(.98,max(.05,q.h21));for(auto&r:q.P)for(auto&x:r)x=(1-m*del)*x+0*del;for(auto&r:q.P){D s=0;for(D x:r)s+=x;for(auto&x:r)x+=(1-s)/m;}
     D mx=*max_element(q.p.begin(),q.p.end());if(mx<.5)for(auto&x:q.p)x=min(1.,x*.7/mx);D la=0;for(size_t i=1;i<q.arr.size();i++)la+=q.arr[i];if(la<.2){q.arr[1]+=.2;D s=0;for(D x:q.arr)s+=x;for(D&x:q.arr)x/=s;}};
  auto S=[&](const Par&z,Res&y){y=solve(z,45,20);return min(y.v,y.root);};
  while(time(0)-t0<sec){Par q=rnd(m);if(q.B>5)continue;if(m==2&&U()<.6){D e=.05*U(),f=.05*U();q.P={{1-e,e},{f,1-f}};}fix(q);
    Res r;D s=S(q,r);n++;
    for(int k=0,f=0;k<200&&f<50&&time(0)-t0<sec;k++){Par z=mut(q);fix(z);Res y;D w=S(z,y);n++;if(w>s)s=w,q=z,r=y,f=0;else f++;if(k==40&&s<-.3)break;}
    if(s>top){top=s;printf("score %.3e ",s);pr(q,r);}}
  printf("average cost m=%d %ld evals top %.3e\n",m,n,top);}
