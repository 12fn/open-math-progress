/* Independent global census: shoot from the LEFT POLE over the whole sphere, written from the ODE only.
   (1-x^2)y'' - 2x y' - (B/D) y = -(Q f S(x) - A)/D ; statuses decided by sign of y-h.
   Residual at the right pole = coefficient of the log-singular mode. No symmetry, no ocean classification assumed. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define M 34
typedef double R;
static R B=2.09,D,A=203,s0=1.239,s2=0.716,fi=.4,fl=.7,fs=.94,hl=-1,hs=-10,cL,cR,Q;
typedef struct{int N,Ol,Or,sg;R res,Teq,TL,TR,tr;} Out;
static R ev(const R*a,R d){R v=0;for(int k=M-1;k>=0;k--)v=v*d+a[k];return v;}
static R dv(const R*a,R d){R v=0;for(int k=M-1;k>=1;k--)v=v*d+k*a[k];return v;}
static R frac(int land,int w){return w?(land?fl:fs):fi;}
static void ser(R x,R y,R v,R f,R*a){R g[3]={(Q*f*(s0-s2*x*x)-A)/D,-2*Q*f*s2*x/D,-Q*f*s2/D},q=1-x*x,b=B/D;a[0]=y;a[1]=v;
 for(int n=0;n<M-2;n++)a[n+2]=(2*x*(n+1.)*(n+1.)*a[n+1]+(n*(n+1.)+b)*a[n]-(n<3?g[n]:0))/(q*(n+1.)*(n+2.));}
static void pol(R T,R f,R*a){R x=-1,g[3]={(Q*f*(s0-s2*x*x)-A)/D,-2*Q*f*s2*x/D,-Q*f*s2/D},b=B/D;a[0]=T;
 for(int n=0;n<M-1;n++)a[n+1]=((n*(n+1.)+b)*a[n]-(n<3?g[n]:0))/(2*(n+1.)*(n+1.));}
static int shoot(R Tp,Out*o,int verbose){
 R x=-1,y=Tp,v=0,a[M];int reg=0,w=Tp>hs,atz=0;o->N=o->Ol=o->Or=0;o->sg=0;o->Teq=0;
 R xe=1-1e-3;int it=0;
 while(1){ if(++it>200000)return 0;
  R h=reg==1?hl:hs, end=reg==0?-cL:reg==1?cR:xe, f=frac(reg==1,w);
  R rad=x==-1?1.:fmin(1-x,1+x),st=.3*rad;int last=0;if(x+st>=end){st=end-x;last=1;}
  if(x==-1)pol(y,f,a);else ser(x,y,v,f,a);
  int sg=w?1:-1;R lo=0,hi=-1; int K=reg==1?2:8;
  for(int j=1;j<=K;j++){R d=st*j/K;if(sg*(ev(a,d)-h)<0){hi=d;break;}lo=d;}
  if(hi>0){ /* root in (lo,hi) */
   R b[M];int sh=(atz&&lo==0);
   for(int i=0;i<60;i++){R m=.5*(lo+hi);R val; if(sh){val=0;for(int k=M-1;k>=1;k--)val=val*m+a[k];}else val=ev(a,m)-h;
     if(sg*val<0)hi=m;else lo=m; if(hi-lo<1e-17)break;}
   R m=.5*(lo+hi); if(x<=0&&x+m>0)o->Teq=ev(a,-x);
   v=dv(a,m);y=h;x+=m;w=!w;atz=1; if(reg==0)o->Ol++;else if(reg==1)o->N++;else o->Or++;
   if(verbose)printf(" cross %d %.15f\n",reg,x);
  } else { if(x<=0&&x+st>0)o->Teq=ev(a,-x);
   y=ev(a,st);v=dv(a,st);x+=st;atz=0;
   if(last){ if(reg==2)break; if(reg==0){o->TL=y;x=-cL;w=y>hl;o->sg=w?1:-1;}else{o->TR=y;x=cR;w=y>hs;} reg++; }
  }}
 R f=frac(0,w),p2=-Q*f*s2/(B+6*D),p0=(Q*f*s0-A+2*D*p2)/B;
 R t=1-x,H=0,Ht=0,c=1,tt=1;for(int n=0;n<40;n++){H+=c*tt;if(n<39){R c1=c*(n*(n+1.)+B/D)/(2*(n+1.)*(n+1.));Ht+=(n+1)*c1*tt;c=c1;}tt*=t;}
 o->res=(1-x*x)*(H*(v-2*p2*x)+Ht*(y-p0-p2*x*x)); o->tr=y; return 1;}
int main(int ac,char**av){
 /* Q TpStar ngrid Nmax alpha(e in angle) [B D/B A s0 s2 fi fl fs hl hs halfangle] */
 Q=atof(av[1]);R T0=atof(av[2]);long n=atol(av[3]);int Nmax=atoi(av[4]);R al=atof(av[5]);R rat=.208,ha=M_PI/8;
 if(ac>6){B=atof(av[6]);rat=atof(av[7]);A=atof(av[8]);s0=atof(av[9]);s2=atof(av[10]);fi=atof(av[11]);fl=atof(av[12]);fs=atof(av[13]);hl=atof(av[14]);hs=atof(av[15]);ha=atof(av[16]);}
 D=rat*B;cL=sin(ha-al);cR=sin(ha+al);
 R lo=getenv("LO")?atof(getenv("LO")):(fi*Q*(s0-s2)-A)/B-1,hi=getenv("HI")?atof(getenv("HI")):(fs*Q*s0-A)/B+1;
 /* grid: uniform plus geometric clustering at T0 and at sea threshold */
 R dec=getenv("DEC")?atof(getenv("DEC")):5.; long tot=3*n;R*g=malloc(sizeof(R)*(4*tot+10));long c=0;
 for(long i=0;i<=n;i++){g[c++]=lo+(hi-lo)*i/n;g[c++]=T0-1.2+2.4*i/n;g[c++]=T0-.25+.5*i/n;}
 for(long i=0;i<n;i++){R d=pow(10,1-dec*i/n);g[c++]=T0+d;g[c++]=T0-d;}
 for(long i=0;i<n/4;i++){R d=pow(10,1-9.*i/(n/4));g[c++]=hs+d;g[c++]=hs-d;}
 int cmp(const void*a,const void*b){R x=*(R*)a,y=*(R*)b;return x<y?-1:x>y;}
 qsort(g,c,sizeof(R),cmp);
 Out*all=malloc(sizeof(Out)*c);char*ok=calloc(c,1);
 #pragma omp parallel for schedule(dynamic,256) num_threads(4)
 for(long i=0;i<c;i++)if(g[i]>=lo&&g[i]<=hi)ok[i]=shoot(g[i],&all[i],0);
 Out p,q;int have=0,count=0;static int per[100000][2];int small=0;
 for(long i=0;i<c;i++){ if(g[i]<lo||g[i]>hi)continue; if(!ok[i]){have=0;continue;} q=all[i];
  if(have&&(p.res<0)!=(q.res<0)){R a=g[i-1],b=g[i];Out m=q,A1=p;for(int k=0;k<80;k++){R z=.5*(a+b);if(z==a||z==b)break;if(!shoot(z,&m,0))break;if((m.res<0)==(A1.res<0))a=z;else b=z;}
   Out ma,mb;shoot(a,&ma,0);shoot(b,&mb,0); R jump=fabs(ma.res-mb.res);
   if(jump<1e-3){count++;if(m.N<100000)per[m.N][m.sg>0]++;if(m.N<=Nmax)printf("Tp=%.12f N=%d Ol=%d Or=%d sgL=%+d Teq=%.10f Tcl=%.7f Tcr=%.7f jump=%.1e\n",a,m.N,m.Ol,m.Or,m.sg,m.Teq,m.TL,m.TR,jump);}
   else printf("DISCONT Tp=%.12f jump %.2e\n",a,jump);}
  p=q;have=1;}
 printf("TOTAL %d\n",count);int top=0;for(int i=0;i<100000;i++)if(per[i][0]+per[i][1])top=i;
 printf("maxN %d; per-N(icy,warm): ",top);for(int i=0;i<=top&&i<400;i++)printf("%d:%d,%d ",i,per[i][0],per[i][1]);puts("");}
