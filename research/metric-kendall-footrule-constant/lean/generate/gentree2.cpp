// Generates the subdivision used by the Lean check of the scalar inequality at p=7/16, lambda=9/16. Natural-number arithmetic in units 1/O, the same formulas as Scalar2.lean.
// usage: gentree2 5200 5000000 tree.txt    (target 5200/1000, largest allowed number of nodes, output file). Nothing in it is trusted: Lean checks every part.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef unsigned long long N; typedef unsigned __int128 W; const N O=1<<20; N TG,CAP;
static N sb(N a,N b){return a>b?a-b:0;} static N up(W a,W b){return (N)(a/b)+1;}
struct B{N l[6],h[6];};
static N peak(N a,N q){if(7*q+7*a<=16*O)return up((W)a*(16*O-7*q),16*O);N s=sb(16*O+7*a,7*q);return up((W)s*s,448*O);}
static bool bound(const B&x,N&out){N b0=x.l[0],b1=x.h[0],a0=x.l[1],a1=x.h[1],y0=x.l[2],y1=x.h[2],z0=x.l[3],z1=x.h[3],q0=x.l[4],q1=x.h[4],r0=x.l[5],r1=x.h[5];
  y1=std::min(y1,std::min(O,up((W)O*O,O+q0)));if(z0>y1)return false;z1=std::min(z1,y1);
  if((W)q0*y0>(W)(O-y0)*O)return false;y0=std::max(y0,std::max(z0,a0+q1?a0*O/(a0+q1):0));if(y0>y1)return false;
  a1=std::min(a1,up((W)O*O,std::max(O,sb(O+r0,up((W)(O-b0)*y1,O)))));if(a0>a1)return false;
  W dt=(W)a0*y1*q1,nt=dt+(W)a0*(O-y1)*O,mt=(W)y1*q1*O;N s=std::max(b0,dt&&nt>mt?(N)((nt-mt)*O/dt):0);
  N g=(N)(((W)O*O+(W)(b0*b0/O)*(y1-z1)+(W)(O-y1)*(N)((W)s*s/O))/(2*O));
  N h=O-up(a1,2),nl=16*O-9*(b0*z0/O),nu=16*O-9*a0;
  N t=std::max(a0,y0>=O?0:(N)((W)q1*y0/(O-y0))),dn=O*O-b0*a0,u=std::max(z0,dn?(N)((W)r1*a0*O/dn):0);
  N be=up((W)b1*z1,O),Ql=up((W)nl*q1,7*O+9*((N)((W)g*t/O))),Qu=up((W)nu*r1,7*O+9*((N)((W)h*u/O))),Kl=up((W)nl*O,7*O+9*(g*a0/O)),Ku=up((W)nu*O,7*O+9*(h*z0/O));
  N Dl=sb(16*O+7*a1,7*q0),Du=sb(16*O+7*be,7*r0);
  out=O+up((W)Dl*(O+Ql),16*O)+up((W)Kl*peak(a1,q0),O)+up((W)Du*(O+Qu),16*O)+up((W)Ku*peak(be,r0),O);return true;}
std::vector<char> code;N cnt[8];
static void go(const B&x,int d){N u;if(code.size()>CAP){fprintf(stderr,"cap\n");exit(1);}if(!bound(x,u)||u<=TG){code.push_back(6);cnt[6]++;return;}
  int k=-1;double best=0;for(int i=0;i<6;i++){if(x.h[i]-x.l[i]<2)continue;N m=(x.l[i]+x.h[i])/2;B a=x,b=x;a.h[i]=m;b.l[i]=m;N ua,ub;if(!bound(a,ua)||ua<TG)ua=TG;if(!bound(b,ub)||ub<TG)ub=TG;
    double s=4.*std::max(ua,ub)+ua+ub-.02*(x.h[i]-x.l[i])*(i==1?1.5:1);if(k<0||s<best){k=i;best=s;}}
  if(k<0||d>90){fprintf(stderr,"stuck d %d u %.5f:",d,u/(double)O);for(int i=0;i<6;i++)fprintf(stderr," [%.6f %.6f]",x.l[i]/(double)O,x.h[i]/(double)O);fprintf(stderr,"\n");exit(1);}N m=(x.l[k]+x.h[k])/2;code.push_back(k);cnt[k]++;B a=x,b=x;a.h[k]=m;b.l[k]=m;go(a,d+1);go(b,d+1);}
int main(int c,char**v){TG=O*(W)atoll(v[1])/1000;CAP=atoll(v[2]);B r;for(int i=0;i<6;i++){r.l[i]=0;r.h[i]=i<4?O:8*O;}go(r,0);
 fprintf(stderr,"target %s nodes %zu leaves %llu\n",v[1],code.size(),cnt[6]);
 if(c>3){FILE*f=fopen(v[3],"w");for(int k:code)fputc('0'+k,f);fclose(f);}}
