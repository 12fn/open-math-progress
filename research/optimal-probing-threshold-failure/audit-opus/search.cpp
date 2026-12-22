// Referee's random search for threshold failures. m = channel states.
// usage: search m seconds seed mode     (mode 0 general random, 1 = local climb on the margin)
#include <bits/stdc++.h>
using namespace std; typedef double D;
struct Par{int m,B,Ep,Es;D a,h12,h21;vector<D>p,arr;vector<vector<D>>P;};
mt19937_64 rg; D U(){return uniform_real_distribution<D>(0,1)(rg);} int I(int a,int b){return a+rg()%(b-a+1);}
struct Res{D v;int E,T,h,i,j;D root;int c,tau;};
// margin: over (E,T,H) and p_i<p_j, min(skip_i-send_i, send_j-skip_j), i.e. send at lower, skip at higher
Res solve(const Par&q,int TM,int KM){
  int m=q.m,B=q.B,K=q.Ep+q.Es;
  vector<vector<D>>L(KM+1,vector<D>(m*m));for(int c=0;c<m;c++)L[0][c*m+c]=1;
  for(int k=1;k<=KM;k++)for(int c=0;c<m;c++)for(int j=0;j<m;j++){D s=0;for(int z=0;z<m;z++)s+=L[k-1][c*m+z]*q.P[z][j];L[k][c*m+j]=s;}
  auto id=[&](int e,int t,int k,int c,int h){return (((e*(TM+1)+t)*(KM+1)+k)*m+c)*2+h;};
  int N=(B+1)*(TM+1)*(KM+1)*m*2;vector<D>J(N,0),F(N,0),J2(N,0);
  vector<D>sk((B+1)*(TM+1)*m*2),se=sk;auto w=[&](int e,int t,int i,int h){return ((e*(TM+1)+t)*m+i)*2+h;};
  int its=q.a==1?3000:min(3000,(int)(log(1e-9)/log(q.a))+20);
  for(int it=0;it<its;it++){
    for(int e=0;e<=B;e++)for(int t=1;t<=TM;t++)for(int k=1;k<=KM;k++)for(int c=0;c<m;c++){
      F[id(e,t,k,c,0)]=q.a*((1-q.h21)*J[id(e,t,k,c,0)]+q.h21*J[id(e,t,k,c,1)]);
      D s=0;for(int x=0;x<(int)q.arr.size();x++)if(q.arr[x]>0){int b=min(B,e+x);s+=q.arr[x]*(q.h12*J[id(b,t,k,c,0)]+(1-q.h12)*J[id(b,t,k,c,1)]);}
      F[id(e,t,k,c,1)]=q.a*s;}
    D dl=0,lo=1e18,hi=-1e18;
    for(int e=0;e<=B;e++)for(int t=1;t<=TM;t++){int u=min(t+1,TM);
      D mn[2][8];
      if(e>=K)for(int h=0;h<2;h++)for(int i=0;i<m;i++){
        D s=t+F[id(e-q.Ep,u,1,i,h)],z=(1-q.p[i])*(t+F[id(e-K,u,1,i,h)])+q.p[i]*F[id(e-K,1,1,i,h)];
        sk[w(e,t,i,h)]=s;se[w(e,t,i,h)]=z;mn[h][i]=min(s,z);}
      for(int k=1;k<=KM;k++)for(int c=0;c<m;c++)for(int h=0;h<2;h++){
        D v=t+F[id(e,u,min(k+1,KM),c,h)];
        if(e>=K){D s=0;for(int j=0;j<m;j++)s+=L[k][c*m+j]*mn[h][j];v=min(v,s);}
        int x=id(e,t,k,c,h);dl=max(dl,fabs(v-J[x]));lo=min(lo,v-J[x]);hi=max(hi,v-J[x]);J2[x]=v;}}
    swap(J,J2);if(dl<1e-10||(q.a==1&&hi-lo<1e-7))break; /* a=1: relative value iteration, average cost */}
  Res r{-1e9,0,0,0,0,0,-1e9,0,0};
  for(int e=K;e<=B;e++)for(int t=1;t<=TM-15;t++)for(int h=0;h<2;h++)for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(q.p[i]<q.p[j]-1e-6){
    D v=min(sk[w(e,t,i,h)]-se[w(e,t,i,h)],se[w(e,t,j,h)]-sk[w(e,t,j,h)]);
    if(v>r.v){D rt=-1e9;int bc=0,bk=0;
      for(int k=1;k<=min(KM,t);k++)for(int c=0;c<m;c++){if(L[k][c*m+i]<1e-9||L[k][c*m+j]<1e-9)continue;
        D s=0;for(int z=0;z<m;z++)s+=L[k][c*m+z]*min(sk[w(e,t,z,h)],se[w(e,t,z,h)]);
        D g=t+F[id(e,min(t+1,TM),min(k+1,KM),c,h)]-s;if(g>rt)rt=g,bc=c,bk=k;}
      r={v,e,t,h,i,j,rt,bc,bk};}}
  return r;}
Par rnd(int m){Par q;q.m=m;q.Ep=I(1,2);q.Es=I(1,3);if(U()<.5)q.Ep=q.Es=1;q.B=q.Ep+q.Es+I(0,4);
  q.a=U()<.3?.9+.07*U():.1+.85*U();q.h12=U()<.3?.02*U():U();q.h21=U()<.3?.02*U():U();
  q.p.resize(m);for(auto&x:q.p)x=U();if(U()<.3)q.p[I(0,m-1)]*=.05;if(U()<.3){int z=I(0,m-1);q.p[z]=1-.05*(1-q.p[z]);}
  int n=I(1,q.B);q.arr.assign(n+1,0);if(U()<.5){q.arr[n]=U()<.5?1:U();q.arr[0]+=1-q.arr[n];}else{D s=0;for(auto&x:q.arr)s+=x=-log(U());for(auto&x:q.arr)x/=s;}
  q.P.assign(m,vector<D>(m));for(auto&r:q.P){D s=0;for(auto&x:r){x=pow(U(),I(1,6));s+=x;}for(auto&x:r)x/=s;}return q;}
D cl(D x){return min(1.,max(0.,x));}
Par mut(Par q){D s=pow(10,-3*U());auto g=[&]{return s*normal_distribution<D>()(rg);};
  for(int r=I(1,3);r--;)switch(I(0,6)){case 0:q.a=min(.97,max(.05,q.a+g()));break;case 1:q.h12=cl(q.h12+g());break;case 2:q.h21=cl(q.h21+g());break;
  case 3:{auto&x=q.p[I(0,q.m-1)];x=cl(x+g());break;}
  case 4:{int i=I(0,q.arr.size()-1),j=I(0,q.arr.size()-1);D d=min(q.arr[i],fabs(g()));q.arr[i]-=d;q.arr[j]+=d;break;}
  default:{auto&r=q.P[I(0,q.m-1)];int i=I(0,q.m-1),j=I(0,q.m-1);D d=min(r[i],fabs(g()));r[i]-=d;r[j]+=d;}}return q;}
void pr(const Par&q,const Res&r){printf("margin %.3e root %.3e a=%.5f B=%d Ep=%d Es=%d h12=%.5f h21=%.5f E=%d T=%d H=%d low=%d high=%d c=%d tau=%d\n p:",r.v,r.root,q.a,q.B,q.Ep,q.Es,q.h12,q.h21,r.E,r.T,r.h?1:2,r.i,r.j,r.c,r.tau);
  for(D x:q.p)printf(" %.5f",x);printf("  arr:");for(D x:q.arr)printf(" %.4f",x);printf("  P:");for(auto&v:q.P){for(D x:v)printf(" %.5f",x);printf(" |");}puts("");fflush(stdout);}
#ifndef LIB
int main(int c,char**v){int m=atoi(v[1]);D sec=atof(v[2]);rg.seed(atoi(v[3]));int mode=atoi(v[4]);D t0=time(0);long n=0,hit=0;D best=-1e9;
  auto sc=[&](const Par&q){n++;return solve(q,q.a>.85?70:40,20);};
  while(time(0)-t0<sec){Par q=rnd(m);Res r=sc(q);
    if(mode)for(int s=0,f=0;s<400&&f<120&&time(0)-t0<sec;s++){Par z=mut(q);Res y=sc(z);if(y.v>r.v){q=z;r=y;f=0;}else f++;}
    if(r.v>1e-7)hit++;if(r.v>best){best=r.v;pr(q,r);}}
  printf("m=%d mode=%d solved %ld instances, %ld with a reversal, best margin %.3e\n",m,mode,n,hit,best);}
#endif
