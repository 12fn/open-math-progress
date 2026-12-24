// The six n=4 speed vectors that had not settled after 4000 items, run on to balance.
// Event-by-event motion (own code, long double: 64 or 113 bits, by machine; at least 64 are asserted), many starts; asserts settling, finite numbers and v1+v2+v3<v4.
#undef NDEBUG
#include <cassert>
#include <cfloat>
#include <cstdio>
#include <cmath>
#include <random>
#include <algorithm>
typedef long double L;
static L item(const L*v,L*p){ L t=0; while(p[3]<1){ L s[4]; s[3]=v[3]; for(int i=2;i>=0;i--) s[i]=p[i]<p[i+1]?v[i]:std::min(v[i],s[i+1]);
  L dt=(1-p[3])/s[3]; int who=-1; for(int i=0;i<3;i++) if(p[i]<p[i+1]&&s[i]>s[i+1]){L d=(p[i+1]-p[i])/(s[i]-s[i+1]); if(d<dt){dt=d;who=i;}}
  for(int i=0;i<4;i++)p[i]+=s[i]*dt; if(who<0)p[3]=1; else p[who]=p[who+1]; for(int i=2;i>=0;i--)p[i]=std::min(p[i],p[i+1]); t+=dt;} return t;}
int main(){ static_assert(LDBL_MANT_DIG>=64,"long double is too short"); printf("long double has %d bits\n",LDBL_MANT_DIG); int lines=0;
 const L V[6][4]={{0.31507L,6.341e-05L,0.46681L,1},{0.12077L,1.6979e-07L,0.47078L,1},{0.60915L,6.4616e-05L,0.11171L,1},{0.64148L,1.725e-05L,0.26621L,1},{0.26309L,0.64912L,0.00011909L,1},{0.16693L,0.756L,4.5772e-05L,1}};
 std::mt19937_64 g(11); std::uniform_real_distribution<double> u(0,1);
 for(auto&v:V){ L S=v[0]+v[1]+v[2]; assert(S<1); L f[4]={0,v[0]/(1+S),(v[0]+v[1])/(1+S),S/(1+S)}; long worst=0; int starts=12;
  for(int q=0;q<starts;q++){ L x[4]={0,u(g),u(g),u(g)}; if(q==0)x[1]=x[2]=x[3]=0; if(q==1)x[1]=x[2]=x[3]=1; std::sort(x,x+4); long k=0; for(;;k++){ L e=0; for(int i=1;i<4;i++){assert(std::isfinite(x[i]));e=std::max(e,std::fabs(x[i]-f[i]));} if(e<1e-10L)break; assert(k<400000000L); item(v,x); x[3]=x[2];x[2]=x[1];x[1]=x[0];x[0]=0; } worst=std::max(worst,k);}
  printf("v=(%Lg,%Lg,%Lg,1) sum of first three %.5Lf: all %d starts within 1e-10 of balance, slowest %ld items\n",v[0],v[1],v[2],S,starts,worst); fflush(stdout); assert(worst>1000); lines++;}
 assert(lines==6); printf("ALL OK\n"); }
