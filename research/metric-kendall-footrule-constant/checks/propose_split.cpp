// Proposes a subdivision tree for check_split.py (floating point, nothing here is trusted). Bound and variables as in that file.
// usage: propose_split pn ln tn maxboxes [part 0..7] ; part j is the slab j/8<=b<=(j+1)/8, its preorder tree goes to stdout, one byte per box: 0-5 split coordinate (upper half first), 6 leaf, 7 infeasible.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;typedef double D;D p,l,T;struct B{D lo[6],hi[6];};
static D peak(D al,D e){D s=e+p*al;if(s<=0)return 0;D w=s/(2*p);return w>=al?al*e:s*w/2;}
// max over q in [q0,q1] of (c-pq)^+(1+mq)+k*peak(al,1-pq), c=1+p*al
static D quad(D al,D q0,D q1,D m,D k){D c=1+p*al;q1=min(q1,c/p);if(q1<=q0)return max(0.,c-p*q0)*(1+m*q0)+k*peak(al,1-p*q0);D P0=peak(al,1-p*q0),P1=peak(al,1-p*q1),s=k*(P1-P0)/(q1-q0),A=c+k*P0-s*q0,Bq=c*m-p+s,C=p*m,w=C>0?Bq/(2*C):(Bq>0?q1:q0);w=min(q1,max(q0,w));return A+Bq*w-C*w*w;}
static D bound(const B&x){D b0=x.lo[0],b1=x.hi[0],a0=x.lo[1],a1=x.hi[1],y0=x.lo[2],y1=x.hi[2],z0=x.lo[3],z1=x.hi[3],q0=x.lo[4],q1=x.hi[4],r0=x.lo[5],r1=x.hi[5];
 y1=min(y1,1/(1+q0));if(q1<8&&a0>0)y0=max(y0,a0/(a0+q1));z1=min(z1,y1);y0=max(y0,z0);if(y0>y1+1e-12||z0>z1+1e-12)return -1;
 a1=min(a1,1/max(1.,1+r0-(1-b0)*y1));if(a0>a1+1e-12)return -1;D E1=0,E2=0,el=1-p*q0,eu=1-p*r0,f=1-l;
 if(el+p*a1>0){D t=b0;if(a0>0)t=max(t,1-1/a0+(1/y1-1)/q1);t=min(t,1.);D G=(1+b0*b0*(y1-z1)+(1-y1)*t*t)/2,k=max(a0,y0>=1?1:min(1.,q1*y0/(1-y0))),n=1-l*b0*z0;D kk=n/(f+l*G*a0),k0=max(a0,y0>=1?1:min(1.,q0*y0/(1-y0)));E1=min((el+p*a1)*(1+n*q1/(f+l*G*k))+kk*peak(a1,el),quad(a1,q0,q1,n/(f+l*G*k0),kk));}
 D be=b1*z1;if(eu+p*be>0){D G=1-a1/2,k=max(z0,b0*a0>=1?1:min(1.,r1*a0/(1-b0*a0))),n=1-l*a0;D kk=n/(f+l*G*z0),k0=max(z0,b0*a0>=1?1:min(1.,r0*a0/(1-b0*a0)));E2=min((eu+p*be)*(1+n*r1/(f+l*G*k))+kk*peak(be,eu),quad(be,r0,r1,n/(f+l*G*k0),kk));}
 return 1+E1+E2;}
int main(int c,char**v){p=atof(v[1])/1000;l=atof(v[2])/1000;T=atof(v[3])/1000-1e-9;long cap=atol(v[4]),n=0,lf=0;bool em=c>5;B r;for(int i=0;i<6;i++){r.lo[i]=0;r.hi[i]=i<4?1:8;}if(em){r.lo[0]=atoi(v[5])/8.;r.hi[0]=r.lo[0]+.125;}vector<B> st{r};D mw=8;
 while(!st.empty()){B x=st.back();st.pop_back();if(++n>cap){fprintf(stderr,"gave up after %ld, stack %zu, box",n,st.size());for(int i=0;i<6;i++)fprintf(stderr," [%.5f,%.5f]",x.lo[i],x.hi[i]);fprintf(stderr," %.5f\n",bound(x));return 1;}
  D u=bound(x);if(u<0){if(em)putchar_unlocked(7);continue;}if(u<=T){lf++;if(em)putchar_unlocked(6);continue;}
  int k=-1;D best=0;for(int i=0;i<6;i++){D m=(x.lo[i]+x.hi[i])/2;B a=x,b=x;a.hi[i]=m;b.lo[i]=m;D ua=max(T,bound(a)),ub=max(T,bound(b)),s=max(ua,ub)*4+ua+ub-(x.hi[i]-x.lo[i])*(i==1?.03:.02);if(k<0||s<best){k=i;best=s;}}
  if(em)putchar_unlocked(k);D m=(x.lo[k]+x.hi[k])/2;mw=min(mw,m-x.lo[k]);B a=x,b=x;a.hi[k]=m;b.lo[k]=m;st.push_back(a);st.push_back(b);}
 fprintf(stderr,"tree complete: boxes %ld leaves %ld smallest side %g\n",n,lf,mw);}
