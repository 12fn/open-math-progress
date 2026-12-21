#include "lower.hpp"
#include <arm_sve.h>
#include <sys/prctl.h>
#include <linux/prctl.h>
struct State{
 int slack[capacity+4]={};
 U id[capacity+4]={},mask[capacity+4]={},packed[capacity+4]={}; int n;


} st[43];
long long nodes[44],work[44],sols;
int best[43];

U weight(int s,int dep){U t=min(s,1<<18)>>10;return (dep<5?300:1400)+t*t;}
U gone[256]; uint64_t cov[capacity];int k=0;
bool dfs(int dep,U *cost,uint64_t covered=0,const Step *last=nullptr){
 nodes[dep]++;
 if(dep==42){sols++;return true;}
 State &s=st[dep],&f=st[dep+1];
 U few=~U(0);int p=-1;
 for(int i=0;i<252;i++)few=min(few,(cost[i]<<8|U(i))|gone[i]);
 if(few<256)return false;
 p=few&255;
 if(dep)last->update(dep-1);
 
 U e1=edge[p];
 for(int z=0;z<s.n;z++){
  int id=s.id[z];const auto& x=rows[id];if((x.mask&e1)!=e1)continue;
  best[dep]=id;
  Step v;if(!v.build(dep,id))continue;


  for(int e:x.e)gone[e]=~U(0);
  int count=0;

  auto pg=svptrue_b32();
  uint8_t table[4][32]={};
  for(int b=0;b<4;b++)for(int i=0;i<28;i++)table[b][i]=U(v.z[i])>>(8*b);
  auto t0=svld2_u8(svptrue_b8(),table[0]);
  auto t1=svld2_u8(svptrue_b8(),table[1]);
  auto t2=svld2_u8(svptrue_b8(),table[2]);
  auto t3=svld2_u8(svptrue_b8(),table[3]);
  #pragma GCC unroll 2
  for(int u=0;u<s.n;u+=4){
   auto valid=svwhilelt_b32(u,s.n);
   auto sl=svld1(pg,s.slack+u);
   auto mask=svld1(pg,s.mask+u);
   auto id=svld1(pg,s.id+u);
   auto vs=svld1(pg,s.packed+u);
   auto indices=svreinterpret_u8(vs);
   auto one=svdup_u8(1);auto zero=svdup_u32(0);
   auto c=svdot_u32(zero,svtbl2_u8(t3,indices),one);
   c=svdot_u32(svlsl_x(pg,c,8),svtbl2_u8(t2,indices),one);
   c=svdot_u32(svlsl_x(pg,c,8),svtbl2_u8(t1,indices),one);
   c=svdot_u32(svlsl_x(pg,c,8),svtbl2_u8(t0,indices),one);
   auto a=svreinterpret_s32(c);
   auto low=svsub_x(svptrue_b64(),svmullb_s64(a,a),4*P);
   auto high=svsub_x(svptrue_b64(),svmullt_s64(a,a),4*P);
   auto dec=svshrnt_n_s64(svshrnb_n_s64(low,22),high,22);
   sl=svsub_x(pg,sl,dec);
   auto both=svand_x(pg,mask,x.mask);
   auto bad=svand_x(pg,both,svsub_x(pg,both,1));
   auto keep=svcmpge(svcmpeq(valid,bad,0),sl,0);
   svst1(pg,f.slack+count,svcompact(keep,sl));
   svst1(pg,f.mask+count,svcompact(keep,mask));
   svst1(pg,f.id+count,svcompact(keep,id));
   svst1(pg,f.packed+count,svcompact(keep,vs));
   count+=svcntp_b32(pg,keep);
  }
  f.n=count;
  if(count<41-dep){for(int e:x.e)gone[e]=0;continue;}
  if(count<300){
   uint64_t have=covered|cov[id];
   for(int j=0;j<count;j++)have|=cov[f.id[j]];
   if(~have){for(int e:x.e)gone[e]=0;continue;}
  }
  alignas(64) U child[256];fill(child,child+252,0);
  #pragma GCC unroll 2
  for(int u=0;u<count;u++){
   auto& y=rows[f.id[u]];
   U w=weight(f.slack[u],dep+1);for(int e:y.e)child[e]+=w;
  }
  if(dfs(dep+1,child,covered|cov[id],&v))return true;
  for(int e:x.e)gone[e]=0;
 }
 return false;
}
bool testp(Graph g){U cost[256];
 assert((prctl(PR_SVE_GET_VL)&PR_SVE_VL_LEN_MASK)==16);init(g);State& s=st[0];
 fill(cost,cost+252,0);s.n=m;
 for(int j=0;j<m;j++){
  int slack=(initial[j]+(1<<22)-1)>>22;U w=weight(slack,0);
  for(int e:rows[j].e)cost[e]+=w;
  s.slack[j]=slack;s.id[j]=j;s.mask[j]=rows[j].mask;
  U w2=0;for(int h=0;h<4;h++){
   int a=rows[j].v[h];w2|=U((a%2)*16+a/2)<<(h*8);
  }
  s.packed[j]=w2;
 }
 int crit[252];iota(crit,crit+252,0);sort(crit,crit+252,[&](int i,int j){return cost[i]<cost[j];});
 uint64_t flag[252]={};for(int i=0;i<64;i++)flag[crit[i]]=uint64_t(1)<<i;
 for(int i=0;i<m;i++){uint64_t v=0;for(int e:rows[i].e)v|=flag[e];cov[i]=v;}
 return dfs(0,cost);
}
#include "driver.hpp"
