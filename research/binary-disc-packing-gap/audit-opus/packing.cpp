#include "common.h"
// End-to-end test of Sections 1-3 on random saturated periodic binary packings.
struct P2{double x,y,p;};struct V{int id[3];int dx[3],dy[3];double ox,oy,s;};
double Lx,Ly;vector<P2>A;
struct Q{double x,y,p;int id,a,b;};
vector<Q> img(double x,double y,double R){vector<Q>o;for(int i=0;i<(int)A.size();i++)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++){double X=A[i].x+a*Lx,Y=A[i].y+b*Ly;if(hypot(X-x,Y-y)<=R+A[i].p)o.push_back({X,Y,A[i].p,i,a,b});}return o;}
vector<V> verts(double smax){vector<V>out;for(int i=0;i<(int)A.size();i++){auto N=img(A[i].x,A[i].y,A[i].p+2*smax+1e-9);vector<Q>M;for(auto&q:N)if(hypot(q.x-A[i].x,q.y-A[i].y)>1e-9&&(q.id>=i))M.push_back(q);
  for(size_t u=0;u<M.size();u++)for(size_t v=u+1;v<M.size();v++){Q q[3]={{A[i].x,A[i].y,A[i].p,i,0,0},M[u],M[v]};double cr=(q[1].x-q[0].x)*(q[2].y-q[0].y)-(q[1].y-q[0].y)*(q[2].x-q[0].x);if(cr<0)swap(q[1],q[2]);if(fabs(cr)<1e-9)continue;
   // each lattice class once: translate so canonical smallest (id,a,b) shift
   double R[3],a[3];for(int k=0;k<3;k++)R[k]=q[k].p;for(int k=0;k<3;k++)a[k]=hypot(q[(k+1)%3].x-q[(k+2)%3].x,q[(k+1)%3].y-q[(k+2)%3].y);double s[2];int n=support(R,a,s);
   for(int k=0;k<n;k++)if(s[k]>-1e-9&&s[k]<smax){double D0=sdist(R,a,s[k],0),D1=sdist(R,a,s[k],1),D2=sdist(R,a,s[k],2),S2=2*area(a[0],a[1],a[2]);double l0=a[0]*D0/S2,l1=a[1]*D1/S2,l2=a[2]*D2/S2;double ox=l0*q[0].x+l1*q[1].x+l2*q[2].x,oy=l0*q[0].y+l1*q[1].y+l2*q[2].y;
     if(fabs(hypot(ox-q[0].x,oy-q[0].y)-R[0]-s[k])>1e-6||fabs(hypot(ox-q[1].x,oy-q[1].y)-R[1]-s[k])>1e-6)continue;
     bool em=true;for(auto&z:img(ox,oy,s[k]))if(hypot(z.x-ox,z.y-oy)-z.p<s[k]-1e-9){em=false;break;}if(!em)continue;
     // canonical: the vertex centre class; dedupe when ids repeat
     bool dup=false;for(auto&o:out){double ex=(o.ox-ox)/Lx,ey=(o.oy-oy)/Ly;if(fabs(ex-round(ex))<1e-8&&fabs(ey-round(ey))<1e-8&&fabs(o.s-s[k])<1e-7)dup=true;}if(dup)continue;
     V w;for(int m=0;m<3;m++)w.id[m]=q[m].id,w.dx[m]=q[m].a,w.dy[m]=q[m].b;w.ox=ox;w.oy=oy;w.s=s[k];out.push_back(w);}}}return out;}
int main(int c,char**v){int runs=atoi(v[1]);mt19937_64 G(atoi(v[2]));uniform_real_distribution<double>U(0,1);double mL=1e9,mV=1e9,mE=1e9,mA=0,mAr=0,mF=0,md=0,ms=0;long nt=0,nv=0;map<array<int,3>,long>cor;int used=0;
 for(int run=0;run<runs;run++){double r=.4532+.0385*U(G);A.clear();int mode=run%3;
  auto ok=[&](double x,double y,double p){for(auto&q:A)for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(hypot(q.x+a*Lx-x,q.y+b*Ly-y)<p+q.p)return false;return true;};
  if(mode==0){Lx=7;Ly=7.3;double f=U(G);for(int t=0;t<4000;t++){double x=U(G)*Lx,y=U(G)*Ly,p=U(G)<f?1:r;if(ok(x,y,p))A.push_back({x,y,p});}}
  else {double st=1+(mode==1?.0:.06*U(G)),jit=st-1;Lx=8*st;Ly=4*sqrt(3.)*st;for(int i=0;i<4;i++)for(int j=0;j<4;j++){double u=U(G);double x=(2*i+(j&1))*st+1e-4*(U(G)-.5)*0,y=j*sqrt(3.)*st;double p=u<.45?r:1; if(U(G)<.12)continue;double mv=p<1?(1-r)*.9*U(G):jit*.4*U(G),ph=2*PI*U(G);A.push_back({x+mv*cos(ph),y+mv*sin(ph),p});}}
  if(A.size()<4)continue;vector<V>T;for(int it=0;it<200;it++){T=verts(3);double b=-1;V*bv=0;for(auto&t:T)if(t.s>b)b=t.s,bv=&t;if(b<r)break;double x=bv->ox,y=bv->oy;A.push_back({x-floor(x/Lx)*Lx,y-floor(y/Ly)*Ly,r});}
  // skip numerically cocircular configurations (dedupe keeps one triangle only)
  if((long)T.size()!=2*(long)A.size()){ms++;continue;}
  used++;Par p=par(slabOf(r));vector<double>as(A.size()),vs(A.size());vector<array<int,3>>co(A.size(),{0,0,0});double SA=0,SE=0;map<array<long,4>,vector<double>>ed;
  double An=ang(2,1+r,1+r),Gn=ang(1+r,1+r,2*r);double e=.5*(PI-(1-r*r)*An)-DD*sqrt(r*(2+r)),f=PI/2-(1-r*r)*Gn-DD*r*sqrt(1+2*r);
  for(auto&t:T){int o[3]={0,1,2};// rotate/reflect so small first
   vector<int>q={0,1,2};stable_sort(q.begin(),q.end(),[&](int a,int b){return A[t.id[a]].p<A[t.id[b]].p;});(void)o;double X[3],Y[3],R[3],a[3],w[3];int ty=0;
   for(int k=0;k<3;k++){int m=q[k];R[k]=A[t.id[m]].p;ty+=R[k]<1;X[k]=A[t.id[m]].x+t.dx[m]*Lx;Y[k]=A[t.id[m]].y+t.dy[m]*Ly;}
   for(int k=0;k<3;k++){a[k]=hypot(X[(k+1)%3]-X[(k+2)%3],Y[(k+1)%3]-Y[(k+2)%3]);w[k]=max(0.,a[k]-R[(k+1)%3]-R[(k+2)%3]);}
   double sl=slack(ty,r,p,w,t.s);mL=min(mL,sl);nt++;double S=area(a[0],a[1],a[2]);SA+=S;SE+=DD*S;
   for(int k=0;k<3;k++){double th=ang(a[k],a[(k+1)%3],a[(k+2)%3]);int id=t.id[q[k]];as[id]+=th;SE-=.5*R[k]*R[k]*th;if(k<ty){int h=ty-1;double th0=h==0?An:h==1?Gn:PI/3;vs[id]+=(h==0?-e:h==1?-f/2:0)+charge(p,h,th-th0,ty==2?w[2]:0);co[id][h]++;}
    int m1=q[(k+1)%3],m2=q[(k+2)%3];double D=sdist(R,a,t.s,k);long i1=t.id[m1],i2=t.id[m2],da=t.dx[m2]-t.dx[m1],db=t.dy[m2]-t.dy[m1];if(i1>i2||(i1==i2&&(da<0||(da==0&&db<0)))){swap(i1,i2);da=-da;db=-db;}ed[{i1,i2,da,db}].push_back(D);}}
  double disc=0;for(auto&q:A)disc+=PI*q.p*q.p;mAr=max(mAr,fabs(SA-Lx*Ly));mF=max(mF,fabs(SE-(DD*Lx*Ly-disc)));md=max(md,disc/(Lx*Ly));
  for(size_t i=0;i<A.size();i++){mA=max(mA,fabs(as[i]-2*PI));if(A[i].p<1){nv++;mV=min(mV,vs[i]-1e-6*(co[i][0]+co[i][1]));cor[co[i]]++;}}
  for(auto&x:ed){double z=0;for(double d:x.second)z+=d;if(x.second.size()%2)puts("ODD EDGE");mE=min(mE,z);}
 }
 printf("packings used %d (skipped as numerically degenerate %.0f) triangles %ld small vertices %ld\n",used,ms,nt,nv);
 printf("max |angle sum-2pi| %.2e  max |triangle area-period| %.2e  max |sum E-(d V-discs)| %.2e\n",mA,mAr,mF);
 printf("min local slack %.3e  min vertex sum minus surplus %.3e  min paired signed distance %.3e  max density %.6f (d=%.6f)\n",mL,mV,mE,md,DD);
 printf("distinct small coronas %zu, (2,2,1) seen %ld\n",cor.size(),cor[{2,2,1}]);}
