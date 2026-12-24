// First interval program for Theorem 7 of the paper: the critical points of U_G(p) = sum over g != 1 of 1/|p - gp|, |p| = 1,
// in the closed triangle cut out by the mirrors, for G = T, T_h, T_d, O, O_h, I, I_h. The exit code is 0 only if everything is proved.
// Build: g++ -std=c++17 -O2 -frounding-math -ffp-contract=off polar.cpp -o polar
//
// Rounding: the processor rounds upwards all the time, and an interval [lo,h] is stored as n = -lo and h.
// Charts: polar coordinates (R,F) = (rho,phi) about each corner of the triangle; rho = 0 is the corner. The elements of G that fix the corner
// give exactly u(phi)/sin(rho), and the program computes the gradient times sin^2(rho) and the Hessian times sin^3(rho), which stay bounded.
// Each point of the triangle is treated in the chart of a corner k with the least value of sin(rho_k)/r_k (r_k: constants of the triangle).
// Parts, by letter:
//   a  T, O, I:       along the three sides the second derivative of U is positive
//   h  T_d, O_h, I_h: the Hessian on the sphere is positive definite in the open triangle. The mirror through the corner that is nearest to a
//                     box is kept apart, because its term is infinite on the mirror: its Hessian is (1/2)(I/s + 2 n n^T/s^3), and the determinant is
//                     bounded below for all s from 0 up to the largest value in the box. Other mirrors may be dropped (positive semidefinite).
//   c  T, O, I, T_h:  no critical point outside small discs; in each disc the matrix of second derivatives is regular, whatever entries are
//                     chosen from its interval enclosure. So each disc has at most one critical point (mean value theorem in a rectangle around it).
#include <cfenv>
#include <cmath>
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <string>
#include <functional>
#include <array>
using namespace std;
typedef double d;
static const d INF=INFINITY;
struct I{
  d n,h;
  I():n(0),h(0){
  }
  I(d x):n(-x),h(x){
  }
  I(d l,d u):n(-l),h(u){
  }
  d lo()const{
    return -n;
  }
  d mid()const{
    return .5*(h-n);
  }
  d wid()const{
    return h+n;
  }
};
static I raw(d n,d h){
  I r;
  r.n=n;
  r.h=h;
  return r;
}
static inline I operator+(I a,I b){
  return raw(a.n+b.n,a.h+b.h);
}
static inline I operator-(I a){
  return raw(a.h,a.n);
}
static inline I operator-(I a,I b){
  return raw(a.n+b.h,a.h+b.n);
}
static inline I operator*(I a,I b){
  d al=-a.n,ah=a.h,bl=-b.n,bh=b.h;
  auto z=[](d x){
    return x!=x?0.:x;
}; // 0*inf -> 0
  return raw(max(max(z((-al)*bl),z((-al)*bh)),max(z((-ah)*bl),z((-ah)*bh))),max(max(z(al*bl),z(al*bh)),max(z(ah*bl),z(ah*bh))));
}
static inline I inv(I a){ // a>=0
  if(a.lo()<0) {
    fprintf(stderr,"inv of negative\n");
    exit(3);
  }
  d l=a.lo()>0?1/a.lo():INF;
  volatile d m=-1;
  return raw(m/a.h,l);
}
static inline I sq(I a){
  I r=a*a;
  if(a.lo()<=0&&a.h>=0) r.n=0;
  else {
    d m=min(fabs(a.lo()),fabs(a.h));
    r.n=(-m)*m;
  }
  return r;
}
static inline I rt(I a){
  d l=max(a.lo(),0.);
  d s=sqrt(l);
  s=nextafter(nextafter(s,0),0);
  return raw(-s,sqrt(a.h));
}
static I hull(I a,I b){
  return raw(max(a.n,b.n),max(a.h,b.h));
}
static I PI_(3.14159265358979311,3.14159265358979356);
static I sinp(d x){ // |x|<=2, alternating Taylor series up to x^33, remainder below the first omitted term
  I X(x),X2=X*X,t=X,s=X;
  for(int k=1;k<=16;k++){
    t=-(t*X2)*inv(I((2.*k)*(2*k+1)));
    s=s+t;
  }
  d e=1e-19;
  return raw(s.n+e,s.h+e);
}
static I sin1(d x){
  if(x<=1.9)return sinp(x);
  I b=PI_-I(x);
  return hull(sinp(b.lo()),sinp(b.h));
}
static I isin(I a){ // a inside [-1.57,pi]: increasing up to pi/2, then decreasing
  if(a.lo()<-1.5707||a.h>3.1416){
    fprintf(stderr,"isin range\n");
    exit(9);
  }
  I r=hull(sin1(a.lo()),sin1(a.h));
  if(a.lo()<1.570797&&a.h>1.570796) r=hull(r,I(1));
  return r;
}
static I icos(I a){ // a inside [-1.57,pi]: use cos x=sin(pi/2-x)
  return isin(PI_*I(.5)-a);
} // leaves the program if a is out of range
typedef array<I,3> V;
typedef array<array<I,3>,3> Mt;
static I dot(const V&a,const V&b){
  return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
}
static V mul(const Mt&M,const V&p){
  return {dot(M[0],p),dot(M[1],p),dot(M[2],p)};
}
static V nrm(V a){
  I n=inv(rt(sq(a[0])+sq(a[1])+sq(a[2])));
  return {a[0]*n,a[1]*n,a[2]*n};
}
static I T; // golden ratio
typedef array<array<d,3>,3> F3;
static F3 fm(const F3&a,const F3&b){
  F3 r;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)r[i][j]=a[i][0]*b[0][j]+a[i][1]*b[1][j]+a[i][2]*b[2][j];
  return r;
}
static bool feq(const F3&a,const F3&b){
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(fabs(a[i][j]-b[i][j])>1e-8)return false;
  return true;
}
static vector<F3> gen(vector<F3> R){
  vector<F3> G{F3{{{1,0,0},{0,1,0},{0,0,1}}}};
  for(size_t i=0;i<G.size();i++)for(auto&r:R){
    F3 X=fm(r,G[i]);
    bool s=false;
    for(auto&g:G)s|=feq(g,X);
    if(!s)G.push_back(X);
    if(G.size()>120)exit(4);
  }
  return G;
}
static I snap(d x){
  d t=(1+sqrt(5.))/2;
  I c[6]={I(0),I(1),I(.5),T*I(.5),(T-I(1))*I(.5),I(0)};
  d f[5]={0,1,.5,t/2,(t-1)/2};
  for(int i=0;i<5;i++)if(fabs(fabs(x)-f[i])<1e-8)return x<0?-c[i]:c[i];
  fprintf(stderr,"snap %g\n",x);
  exit(5);
}
struct El{
  Mt M;
  I w;
};
struct Ch{
  V a,e,f;
  int m;
  I ang;
  vector<El> reg;
  I kap;
  vector<int> mir;
  d r; // mir: mirrors through a at angle j*pi/m
  vector<char> isref;
};
struct Prob{
  string name;
  vector<F3> G;
  vector<V> cor;
  vector<int> ord;
  vector<Ch> ch;
};
static bool isrefl(const F3&g){
  d tr=g[0][0]+g[1][1]+g[2][2];
  d det=g[0][0]*(g[1][1]*g[2][2]-g[1][2]*g[2][1])-g[0][1]*(g[1][0]*g[2][2]-g[1][2]*g[2][0])+g[0][2]*(g[1][0]*g[2][1]-g[1][1]*g[2][0]);
  return det<0&&fabs(tr-1)<1e-8;
}
static void build(Prob&P){
  d side[3];
  for(int k=0;k<3;k++){
    side[k]=acos(dot(P.cor[(k+1)%3],P.cor[(k+2)%3]).mid());
  }
  for(int k=0;k<3;k++){
    Ch c;
    c.a=P.cor[k];
    V b=P.cor[(k+1)%3],z=P.cor[(k+2)%3];
    I ab=dot(c.a,b);
    V e;
    for(int i=0;i<3;i++)e[i]=b[i]-ab*c.a[i];
    c.e=nrm(e);
    V&a=c.a;
    V f={a[1]*c.e[2]-a[2]*c.e[1],a[2]*c.e[0]-a[0]*c.e[2],a[0]*c.e[1]-a[1]*c.e[0]};
    if(dot(f,z).h<0)for(auto&x:f)x=-x;
    c.f=f;
    c.m=P.ord[k];
    c.ang=PI_*inv(I((d)c.m));
    d an=atan2(dot(f,z).mid(),dot(c.e,z).mid());
    if(fabs(an-M_PI/c.m)>1e-9){
      fprintf(stderr,"angle\n");
      exit(6);
    }
    c.r=(side[(k+1)%3]+side[(k+2)%3]-side[k])/2;
    c.kap=I(0);
    vector<F3> seen;
    for(auto&g:P.G){
      bool id=true;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)id&=fabs(g[i][j]-(i==j))<1e-8;
      if(id)continue;
      d s=0;
      for(int i=0;i<3;i++){
        d t=-a[i].mid();
        for(int j=0;j<3;j++)t+=g[i][j]*a[j].mid();
        s+=fabs(t);
      }
      if(s<1e-8){
        d tr=g[0][0]+g[1][1]+g[2][2];
        if(isrefl(g)){ // mirror normal n in span(e,f): g e = e-2(n.e)n -> angle of the mirror line = half the angle of g e
          d x=0,y=0;
          for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            x+=c.e[i].mid()*g[i][j]*c.e[j].mid();
            y+=c.f[i].mid()*g[i][j]*c.e[j].mid();
          }
          d h=atan2(y,x)/2;
          if(h<-1e-9)h+=M_PI;
          int J=(int)lround(h/(M_PI/c.m));
          if(fabs(h-J*M_PI/c.m)>1e-8)exit(7);
          c.mir.push_back(J%c.m);
      } else {
          d w=acos(max(-1.,min(1.,(tr-1)/2)));
          int q=0;
          d kk=0;
          for(int n=2;n<=5&&!q;n++)for(int j=1;j<n;j++)if(fabs(w-2*M_PI*j/n)<1e-7){
            q=n;
            kk=j;
            break;
          }
          if(!q)exit(8);
          c.kap=c.kap+inv(I(2)*isin(PI_*I(kk)*inv(I((d)q))));
        }
        continue;
      }
      F3 gt;
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)gt[i][j]=g[j][i];
      bool dup=false;
      for(auto&h:seen)dup|=feq(h,gt);
      if(dup&&!feq(g,gt))continue;
      seen.push_back(g);
      El E;
      E.w=I(feq(g,gt)?1:2);
      for(int i=0;i<3;i++)for(int j=0;j<3;j++)E.M[i][j]=I(i==j?2:0)-snap(g[i][j])-snap(g[j][i]);
      c.reg.push_back(E);
      c.isref.push_back(isrefl(g));
    }
    P.ch.push_back(c);
  }
}
struct Ev{
  I s,c,sp,cp;
  V p,r,t;
  I g1,g2,h11,h12,h22;
}; // g*sin^2(rho), h*sin^3(rho) in the orthonormal frame, without the "hot" mirror if hot>=0
static void frame(const Ch&c,I R,I F,Ev&e){
  e.s=isin(R);
  e.c=icos(R);
  e.sp=isin(F);
  e.cp=icos(F);
  for(int i=0;i<3;i++){
    I q=c.e[i]*e.cp+c.f[i]*e.sp;
    e.p[i]=c.a[i]*e.c+q*e.s;
    e.r[i]=q*e.c-c.a[i]*e.s;
    e.t[i]=c.f[i]*e.cp-c.e[i]*e.sp;
  }
}
// false: no bound (the box may contain a singular point). dropref: leave out mirrors that are too close (their Hessian is semidefinite)
static bool ev(const Ch&c,I R,I F,Ev&e,int hot,bool dropref){
  frame(c,R,F,e);
  if(e.s.lo()<0)e.s.n=0;
  I s2=sq(e.s),s3=s2*e.s,G1,G2,A,B,D;
  I z(0);
  G1=G2=A=B=D=z;
  for(size_t i=0;i<c.reg.size();i++){
    const El&E=c.reg[i];
    V Mp=mul(E.M,e.p);
    I q=dot(e.p,Mp);
    if(q.lo()<=0||(dropref&&c.isref[i]&&q.h>3*q.lo())){
      if(dropref&&c.isref[i])continue;
      return false;
    }
    I r1=rt(inv(q)),q1=inv(q),r3=r1*q1,r5=r3*q1;
    I x=dot(e.r,Mp),y=dot(e.t,Mp);
    V Mr=mul(E.M,e.r),Mt_=mul(E.M,e.t);
    G1=G1-E.w*(r3*x);
    G2=G2-E.w*(r3*y);
    I t3=I(3)*r5;
    A=A+E.w*(t3*sq(x)-r3*dot(e.r,Mr)+r1);
    B=B+E.w*(t3*x*y-r3*dot(e.r,Mt_));
    D=D+E.w*(t3*sq(y)-r3*dot(e.t,Mt_)+r1);
  }
  I C2=sq(e.c);
  G1=G1*s2-e.c*c.kap;
  G2=G2*s2;
  A=A*s3+c.kap*(I(1)+C2);
  B=B*s3;
  D=D*s3-c.kap*C2;
  for(int j:c.mir){
    if(j==hot)continue;
    I x=j==0?F:c.ang*I((d)j)-F;
    if(x.lo()<0)x.n=0;
    I S=isin(x),K=icos(x);
    if(S.lo()<0)S.n=0;
    I si=inv(S),sg(j==0?1:-1),si2=sq(si),si3=si2*si,hf(.5);
    G1=G1-e.c*hf*si;
    G2=G2-sg*hf*K*si2;
    A=A+hf*s2*si+C2*si;
    B=B+sg*e.c*K*si2;
    D=D+hf*s2*si+sq(K)*si3;
  }
  e.g1=G1;
  e.g2=G2;
  e.h11=A;
  e.h12=B;
  e.h22=D;
  return true;
}
static bool outside(const Prob&P,int k,const Ev&e){
  const Ch&c=P.ch[k]; // certainly outside the triangle or closer (scaled) to another corner
  for(int j=0;j<3;j++)if(j!=k){
    I dj=dot(P.ch[j].a,e.p);
    I sj=I(1)-sq(dj);
    I l=sj*sq(I(c.r)),r=sq(e.s)*sq(I(P.ch[j].r));
    if(dj.lo()>0&&l.h<r.lo())return true;
  }
  // opposite edge: triple product sign
  const V&u=P.ch[(k+1)%3].a,&v=P.ch[(k+2)%3].a;
  V n={u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]};
  I x=dot(n,e.p),y=dot(n,c.a);
  if((y.lo()>0&&x.h<0)||(y.h<0&&x.lo()>0))return true;
  return false;
}
static long cells;
static vector<array<d,2>> bad;
struct Crit{
  int k;
  d rho,phi;
  V p;
  d rad;
  d hr,hp;
  int det;
  int kind;
};
static void sweep(int depth,I R,I F,const function<int(I,I)>&test){ // test: 1 done, 0 split
  cells++;
  if(test(R,F))return;
  if(depth>44||R.wid()<1e-9){
    bad.push_back({R.mid(),F.mid()});
    return;
  }
  if(cells>60000000){
    bad.push_back({-1,-1});
    return;
  }
  d s=sin(max(R.mid(),1e-3));
  if(R.wid()>F.wid()*max(s,.05)){
    d m=R.mid();
    sweep(depth+1,I(R.lo(),m),F,test);
    sweep(depth+1,I(m,R.h),F,test);
} else {
    d m=F.mid();
    sweep(depth+1,R,I(F.lo(),m),test);
    sweep(depth+1,R,I(m,F.h),test);
  }
}
static bool grads(const Ch&c,I R,I F,Ev&e,I&U1,I&U2){
  if(!ev(c,R,F,e,-1,false))return false;
  I si=inv(e.s);
  U1=e.g1*si*si;
  U2=e.g2*si;
  return true;
}
static void hess(const Ev&e,I&A,I&B,I&D){
  I si=inv(e.s),s2=si*si;
  A=e.h11*s2*si;
  B=(e.h12+e.c*e.g2)*s2;
  D=(e.h22-e.c*e.g1)*si;
}
static bool no0(I x){
  return x.lo()>0||x.h<0;
}
int main(){
  fesetround(FE_UPWARD);
  setvbuf(stdout,0,_IOLBF,0);
  volatile d x1=1,x3=3;
  if(!(x1/x3+(-x1)/x3>0)){ // positive only if both quotients are rounded upwards
    puts("rounding FAIL");
    return 1;
  }
  T=(I(1)+rt(I(5)))*I(.5);
  d t=T.mid();
  {
    for(d x=-1.55;x<3.1;x+=.0137){
      I s=isin(I(x));
      if(s.lo()>sin(x)+1e-15||s.h<sin(x)-1e-15){
        puts("sine FAIL");
        return 1;
      }
    }
    printf("sine test passed\n");
  }
  F3 C{{{0,1,0},{0,0,1},{1,0,0}}},H{{{-1,0,0},{0,-1,0},{0,0,1}}},S{{{0,-1,0},{1,0,0},{0,0,1}}},Mx{{{0,1,0},{1,0,0},{0,0,1}}},N{{{-1,0,0},{0,-1,0},{0,0,-1}}},K;
  d n[3]={.5,(t-1)/2,t/2};
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)K[i][j]=2*n[i]*n[j]-(i==j);
  I o(1),z(0);
  V z001{z,z,o},v111=nrm({o,o,o}),vm11=nrm({-o,o,o}),v011=nrm({z,o,o});
  vector<V> cT{z001,v111,vm11},cO{z001,v111,v011};
  vector<int> oT{2,3,3},oO{4,3,2};
  // icosahedral triangle: find the 5-fold axis next to the 2-fold axis (0,0,1) among (0,1,phi),(1,0,phi), and the 3-fold axis between
  vector<F3> GI=gen({C,H,K});
  V f1=nrm({z,o,T}),f2=nrm({o,z,T});
  auto fixes=[&](V a){
    int c=0;
    for(auto&g:GI){
      d s=0;
      for(int i=0;i<3;i++){
        d q=-a[i].mid();
        for(int j=0;j<3;j++)q+=g[i][j]*a[j].mid();
        s+=fabs(q);
      }
      c+=s<1e-8;
    }
    return c;
};
  V five=fixes(f1)==5?f1:f2;
  I ti=T-o;
  V t1=nrm({z,ti,T}),t2=nrm({ti,z,T});
  V three=fixes(t1)==3?t1:t2;
  if(fixes(five)!=5||fixes(three)!=3)return 2;
  vector<V> cI{five,three,z001};
  vector<int> oI{5,3,2};
  struct J{
    string n;
    vector<F3> g;
    vector<V> c;
    vector<int> o;
    char mode;
};
  vector<J> L={
    {"T",{C,H},cT,oT,'a'},{"O",{C,H,S},cO,oO,'a'},{"I",{C,H,K},cI,oI,'a'},
    {"Td",{C,H,Mx},cT,oT,'h'},{"Oh",{C,H,S,N},cO,oO,'h'},{"Ih",{C,H,K,N},cI,oI,'h'},
    {"T",{C,H},cT,oT,'c'},{"O",{C,H,S},cO,oO,'c'},{"I",{C,H,K},cI,oI,'c'},{"Th",{C,H,N},cO,oO,'c'}};
  bool all=true;
  for(auto&q:L){
    Prob P;
    P.name=q.n;
    P.G=gen(q.g);
    P.cor=q.c;
    P.ord=q.o;
    build(P);
    bad.clear();
    cells=0;
    printf("%c %-2s order %3zu: ",q.mode,q.n.c_str(),P.G.size());
    if(q.mode=='a'){ // U'' > 0 along the three mirror arcs (orbit under the rotation group = whole orbit)
      for(int k=0;k<3;k++){
        Ch&c=P.ch[k];
        I rr=I(c.r)*I(1.01);
        for(int j=0;j<3;j++)if(j!=k){
          if(!(icos(rr+I(P.ch[j].r)*I(1.01)).h<dot(c.a,P.ch[j].a).lo())){
            puts("cover");
            all=false;
          }
        }
        for(int side=0;side<2;side++){
          I F=side?c.ang:I(0);
          function<void(I,int)> go=[&](I R,int dep){
            cells++;
            Ev e;
            if(ev(c,R,F,e,-1,false)&&e.h11.lo()>0)return;
            if(dep>40){
              bad.push_back({R.mid(),F.mid()});
              return;
            }
            d m=R.mid();
            go(I(R.lo(),m),dep+1);
            go(I(m,R.h),dep+1);
        };
          go(I(0,rr.h),0);
        }
      }
      printf("second derivative along all three mirror arcs positive: %s, %ld intervals\n",bad.empty()?"PROVED":"FAILED",cells);
      all&=bad.empty();
    }
    d rmax=0;
    for(int i=0;i<3;i++)rmax=max(rmax,acos(dot(P.cor[i],P.cor[(i+1)%3]).lo())+1e-6);
    if(q.mode=='h'){
      for(int k=0;k<3;k++){
        Ch&c=P.ch[k];
        auto test=[&](I R,I F)->int{
          Ev e;
          frame(c,R,F,e);
          if(e.s.lo()<0)e.s.n=0;
          if(outside(P,k,e))return 1;
          if(F.wid()>.3)return 0;
          int hot=F.mid()<c.ang.mid()/2?0:1;
          if(!ev(c,R,F,e,hot,true))return 0;
          I x=hot==0?F:c.ang-F;
          if(x.lo()<0)x.n=0;
          if(x.h>1.2)return 0;
          I sx=isin(x),cx=icos(x);
          if(sx.lo()<0)sx.n=0;
          I tau=sx*inv(cx);
          if(hot)tau=-tau;
          I add(((I(.5)*sq(e.s))*inv(I(sx.h))).lo());
          I a=e.h11+add,b=e.h12,D=e.h22+add;
          I Q=a-I(2)*b*e.c*tau+D*sq(e.c)*sq(tau);
          I w=sq(I(cx.lo()))*inv(I(sx.h)*I(sx.h)*I(sx.h));
          if(!(a.lo()>0&&Q.lo()>0))return 0;
          I det=a*D-sq(b)+I(w.lo())*I(Q.lo());
          return det.lo()>0;
      };
        sweep(0,I(0,rmax),I(0,c.ang.h),test);
      }
      printf("spherical Hessian positive definite on the whole open triangle: %s, %ld boxes\n",bad.empty()?"PROVED":"FAILED",cells);
      all&=bad.empty();
    }
    if(q.mode=='c'){
      vector<Crit> cr; // floating-point search
      for(int k=0;k<3;k++){
        Ch&c=P.ch[k];
        for(int a=1;a<=8;a++)for(int b=0;b<=8;b++){
          d R=c.r*1.5*a/8,F=c.ang.mid()*b/8;
          bool ok=true;
          for(int it=0;it<80&&ok;it++){
            Ev e;
            I u,v,A,B,D;
            if(R<.02||R>1.5||F<-.5||F>c.ang.mid()+.5||!ev(c,I(R),I(F),e,-1,false)){
              ok=false;
              break;
            }
            I si=inv(e.s);
            u=e.g1*si*si;
            v=e.g2*si;
            hess(e,A,B,D);
            d dt=A.mid()*D.mid()-B.mid()*B.mid();
            d x=(D.mid()*u.mid()-B.mid()*v.mid())/dt,y=(A.mid()*v.mid()-B.mid()*u.mid())/dt;
            d nn=hypot(x,y),l=nn>.03?.03/nn:1;
            if(!(nn<1e9)){
              ok=false;
              break;
            }
            R-=l*x;
            F-=l*y;
            if(it==79&&nn>1e-9)ok=false;
          }
          if(!ok||F<-1e-7||F>c.ang.mid()+1e-7)continue;
          Ev e;
          frame(c,I(R),I(F),e);
          if(outside(P,k,e))continue; // found in another chart
          bool dup=false;
          for(auto&x:cr){
            d s=0;
            for(int i=0;i<3;i++)s+=fabs(x.p[i].mid()-e.p[i].mid());
            dup|=s<1e-6;
          }
          if(dup)continue;
          bool edge=F<1e-7||F>c.ang.mid()-1e-7;
          const V&u=P.ch[(k+1)%3].a,&v=P.ch[(k+2)%3].a;
          d tp=0;
          for(int i=0;i<3;i++)tp+=(u[(i+1)%3].mid()*v[(i+2)%3].mid()-u[(i+2)%3].mid()*v[(i+1)%3].mid())*e.p[i].mid();
          edge|=fabs(tp)<1e-7;
          if(F<1e-7&&F>-1e-7)F=0;
          frame(c,I(R),I(F),e);
          cr.push_back({k,R,F,e.p,0,0,0,0,edge});
        }
      }
      for(auto&x:cr){
        Ch&c=P.ch[x.k];
        for(d r=.02;r>1e-5;r/=2){
          d hp=asin(min(1.,sin(r)/sin(x.rho)))*1.02+1e-9,hr=r*1.02;
          Ev e;
          I A,B,D;
          if(!ev(c,I(x.rho-hr,x.rho+hr),I(x.phi-hp,x.phi+hp),e,-1,false))continue;
          hess(e,A,B,D);
          I A_D=A*D-B*B;
          if(no0(A_D)){
            x.rad=r;
            x.det=A_D.lo()>0?1:-1;
            break;
          }
        }
        if(!x.rad){
          printf("disc not regular ");
          all=false;
        }
      }
      for(int k=0;k<3;k++){
        Ch&c=P.ch[k];
        auto test=[&](I R,I F)->int{
          Ev e;
          frame(c,R,F,e);
          if(e.s.lo()<0)e.s.n=0;
          if(outside(P,k,e))return 1;
          for(auto&x:cr)if(dot(x.p,e.p).lo()>icos(I(x.rad)).h)return 1;
          if(!ev(c,R,F,e,-1,false))return 0;
          if(no0(e.g1)||no0(e.g2))return 1;
          if(R.wid()>.05||F.wid()>.3||!(e.s.lo()>0))return 0;
          I A,B,D;
          hess(e,A,B,D);
          Ev m;
          I u,v;
          if(!grads(c,I(R.mid()),I(F.mid()),m,u,v))return 0;
          I dr=R-I(R.mid()),df=F-I(F.mid());
          return no0(u+A*dr+B*df)||no0(v+B*dr+D*df);
      };
        sweep(0,I(0,rmax),I(0,c.ang.h),test);
      }
      printf("no critical point in the closed triangle outside %zu discs: %s, %ld boxes\n",cr.size(),bad.empty()?"PROVED":"FAILED",cells);
      all&=bad.empty();
      fesetround(FE_TONEAREST); // for the decimal digits only
      for(auto&x:cr){
        printf("      disc of radius %.4f around (%.4f, %.4f, %.4f), %s, Hessian determinant %s on the disc\n",x.rad,fabs(x.p[0].mid()),x.p[1].mid(),x.p[2].mid(),x.kind?"on a side":"inside",x.det>0?"positive":"negative");
      }
      fesetround(FE_UPWARD);
      size_t expected=q.n=="Th"?2:4,sides=0;
      for(auto&x:cr)sides+=x.kind;
      if(cr.size()!=expected||sides!=(q.n=="Th"?2u:3u)){
        puts("unexpected number of discs");
        all=false;
      }
    }
    for(size_t i=0;i<bad.size()&&i<4;i++)printf("      left over near rho=%g phi=%g\n",bad[i][0],bad[i][1]);
  }
  puts(all?"polar: ALL PROVED":"polar: NOT ALL PROVED");
  return all?0:1;
}
