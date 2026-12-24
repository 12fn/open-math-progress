// second program: h <= 1 on (-1,1), h <= 0 for |x|>=1, for the eight lines of Table 2 (0 < lam <= 3). Mean value form in (lam,x), own functions.
#define NOMAIN
#include "ver.cpp"
struct Q{V q,qx;};
static void c4(V z,V&f,V&fz){ D8 m=midp(z),wd=radp(z,m); V w(wd,wd),M(m,m),q=sq(M); if(hi8(mag(M))>4)abort(); V a=horner(cC4,16,q)+E1em(1e-17),b=M*horner(cC4a,15,q)+E1em(1e-17); f=a+pm((mag(b)*w+mulp(w*w,1./700)).u); fz=b+pm(mulp(w,1./350).u); }
static Q qm(int m,V x){ Q r{V(0.),V(0.)}; if(m==0)return r; for(int j=-m;j<=m;j++){ CS c=csV(PI_*(mulp(x,2)+V((double)j))); double b=2*BIN[m][abs(j)]; r.q=r.q+mulp(c.s0,b); r.qx=r.qx+mulp(TWOPI*c.s1,b);} return r;}
struct SKv{V c,x,l,B;}; static SKv SK(V x){Q a=qm(F.m1,x),b=qm(F.m2,x);SKv s;s.c=P.K1c*a.q+P.K2c*b.q;s.x=P.K1*a.qx+P.K2*b.qx;s.l=P.d1*a.q+P.d2*b.q;s.B=P.K1*a.q+P.K2*b.q;return s;}
static long nb=0;static double mi=9,mo=9;
static V lowout(V x){ D8 m=midp(x);V M(m,m),w=pm(radp(x,m)),W=pm(P.w.u),p2=sq(PI_); auto s=SK(M),b=SK(x); V q=sq(M),X=sq(x); V g=one()+(P.Ac-one())*q-p2*q*(q-one())*s.c; V gx=mulp((P.A-one())*x,2)-p2*(mulp(x*X,4)-mulp(x,2))*b.B-p2*X*(X-one())*b.x; V gl=X*(P.dA-p2*(X-one())*b.l); return g+w*gx+W*gl; }
static V lowin(V x){ // (1-h)/x^2 on [0,.6]
  D8 m=midp(x);V M(m,m),w=pm(radp(x,m)),W=pm(P.w.u),p2=sq(PI_); auto s=SK(M),b=SK(x); V f,fz,f0,fz0;c4(TWOPI*M,f0,fz0);c4(TWOPI*x,f,fz); CS c0=csV(PI_*M),c=csV(PI_*x); V i0=inv(one()-sq(M)),i=inv(one()-sq(x));
  V g=mulp(p2*f0,8)-sq(c0.s0)*(P.Ac*i0+p2*s.c); V in=P.A*i+p2*b.B; V gx=mulp(p2*TWOPI*fz,8)-mulp(c.s0*c.s1*PI_*in,2)-sq(c.s0)*(mulp(x*P.A*sq(i),2)+p2*b.x); V gl=-(sq(c.s0)*(P.dA*i+p2*b.l)); return g+w*gx+W*gl; }
static V lownear(V x){ V d=one()-x; d=clip0(d); auto b=SK(x); CS c=csV(PI_*d); V s2=sq(c.s0),X=sq(x); V h=d*s2*(one()+(P.A-one())*X)*inv(X*(one()+x))+sq(PI_*d)*s2*b.B; return one()-h; }
typedef V(*Fn)(V); static bool cover(Fn f,double a,double b,int n0,double&mn_){ std::vector<Pc>q; for(int i=0;i<n0;i++)q.push_back({a+(b-a)*i/n0,i==n0-1?b:a+(b-a)*(i+1)/n0,0}); while(!q.empty()){std::vector<Pc>nx;for(size_t i=0;i<q.size();i+=8){alignas(64)double l[8],u[8];for(int j=0;j<8;j++){Pc e=i+j<q.size()?q[i+j]:q[i];l[j]=e.a;u[j]=e.b;} V g=f(V(_mm512_load_pd(l),_mm512_load_pd(u)));nb+=8;for(int j=0;j<8&&i+j<q.size();j++){double lo=lane(g.l,j);if(lo>0){mn_=std::min(mn_,lo);continue;} Pc e=q[i+j];if(e.b-e.a<2e-4)return false;double m=.5*(e.a+e.b);nx.push_back({e.a,m,0});nx.push_back({m,e.b,0});}} q.swap(nx);} return true;}
static bool tail8(){ // x>=8: |q_m| = 2 C(2m,m)4^-m |sinc 2x| / prod(4x^2/i^2-1); x^4|q_m| decreases for m>=2
  V t=mulp(V(BIN[F.m2][0]),2)*V(4096.)/mulp(TWOPI,8); for(int i=1;i<=F.m2;i++)t=t*inv(V(256.)/V((double)i*i)-one()); V r=one()-sq(PI_)*mag(P.K2)*t; if(!(lo8(r)>0))return false; // 1 - pi^2|K2|x^4|q_m2|
  V s=mulp(P.A-one(),8)-PI_*inv(V(8.))*mag(P.K1); return lo8(s)>=0; } // a x^2 >= pi^2 |K1| x/(8 pi)
static bool lr(double a,double b,int dep){ lc=.5*(a+b);lamset(a,b); if(tail8()&&cover(lowout,1,8,56,mo)&&cover(lowin,0,.6,8,mi)&&cover(lownear,.6,1,8,mi)){nl++;return true;} if(dep>10){printf("FAIL [%g,%g]\n",a,b);return false;} double m=.5*(a+b);return lr(a,m,dep+1)&&lr(m,b,dep+1);}
int main(int c,char**v){vinit();binit();aninit();bool all=true;for(int k=0;k<8;k++){F=FAM[k];nl=nb=0;mi=mo=9;double w=F.kap>0?.05:.02;int n=std::max(1,(int)ceil((F.kap>0?log(F.l1/F.l0):F.l1-F.l0)/w-1e-9));double a=F.l0;bool ok=true;for(int i=0;i<n&&ok;i++){double b=i==n-1?F.l1:F.kap>0?F.l0*exp((i+1)*log(F.l1/F.l0)/n):F.l0+(F.l1-F.l0)*(i+1)/n;ok=lr(a,b,0);a=b;}
  printf("(H) family %d lam [%g,%g]: %s; lam-boxes %ld x-boxes %ld; least lower bounds inside %.2e outside %.2e\n",k,F.l0,F.l1,ok?"PROVED":"NOT PROVED",nl,nb,mi,mo);fflush(stdout);all&=ok;} puts(all?"ALL PROVED":"NOT ALL");}
