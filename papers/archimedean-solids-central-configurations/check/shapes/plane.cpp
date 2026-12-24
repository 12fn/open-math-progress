// Second interval program for Theorem 7 of the paper, written separately from polar.cpp and without common code.
// All critical points of U_G(p) = sum over g != 1 of |p - gp|^(-s) (s = 0: of -log|p - gp|) in the closed triangle cut out by the mirrors.
// Build: g++ -std=c++17 -O2 -ffp-contract=off plane.cpp -o plane      Run: ./plane [s [depth]]   (default 1 19)
// The exit code is 0 only if the expected number of critical points is proved for all seven groups.
//
// Rounding: every operation is widened by one unit in the last place on both sides.
// Chart: P = c1 + a(c2-c1) + b(c3-c1) in the plane through the three corners. With N = |P|^2 and Q = |(1-g)P|^2 the term (N/Q)^(s/2) does not
// depend on the length of P, so critical points in the chart are critical points on the sphere.
// The triangle is cut into 4 triangles again and again. A small triangle is dropped if in one of 12 directions, or in the radial direction at a
// corner, the derivative has one sign. The triangles that are left form clusters, and Krawczyk's test shows for a rectangle around each cluster that
// it contains exactly one critical point.
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdlib>
#include <algorithm>
#include <functional>
using namespace std;
static double dn(double x){
  return nextafter(x,-INFINITY);
}
static double up(double x){
  return nextafter(x,INFINITY);
}
struct I{
  double l,h;
  I(double a=0):l(a),h(a){
  }
  I(double a,double b):l(a),h(b){
  }
};
I operator+(I a,I b){
  return I(dn(a.l+b.l),up(a.h+b.h));
}
I operator-(I a){
  return I(-a.h,-a.l);
}
I operator-(I a,I b){
  return a+(-b);
}
I operator*(I a,I b){
  double p[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};
  return I(dn(*min_element(p,p+4)),up(*max_element(p,p+4)));
}
I inv(I a){
  if(a.l<=0&&a.h>=0) return I(-INFINITY,INFINITY);
  return I(dn(1/a.h),up(1/a.l));
}
I operator/(I a,I b){
  return a*inv(b);
}
I sq(I a){
  double x=fabs(a.l),y=fabs(a.h),m=max(x,y),n=(a.l<=0&&a.h>=0)?0:min(x,y);
  return I(max(0.0,dn(n*n)),up(m*m));
}
I rt(I a){
  return I(max(0.0,dn(sqrt(max(0.0,a.l)))),up(sqrt(max(0.0,a.h))));
}
I hull(I a,I b){
  return I(min(a.l,b.l),max(a.h,b.h));
}
struct V{
  I x[3];
};
V operator+(V a,V b){
  V r;
  for(int i=0;i<3;i++)r.x[i]=a.x[i]+b.x[i];
  return r;
}
V operator-(V a,V b){
  V r;
  for(int i=0;i<3;i++)r.x[i]=a.x[i]-b.x[i];
  return r;
}
V operator*(I s,V a){
  V r;
  for(int i=0;i<3;i++)r.x[i]=s*a.x[i];
  return r;
}
I dot(V a,V b){
  return a.x[0]*b.x[0]+a.x[1]*b.x[1]+a.x[2]*b.x[2];
}
I n2(V a){
  return sq(a.x[0])+sq(a.x[1])+sq(a.x[2]);
}
V hull(V a,V b){
  V r;
  for(int i=0;i<3;i++)r.x[i]=hull(a.x[i],b.x[i]);
  return r;
}
I PHI;
struct M{
  double d[3][3];
  I m[3][3];
  bool refl;
  V n;
  /*unit normal*/
};
double snapv(double x,I&o){
  double f=(1+sqrt(5.0))/2;
  struct{double v;I i;}t[]={{0,I(0)},{1,I(1)},{.5,I(.5)},{f/2,PHI*I(.5)},{(f-1)/2,(PHI-I(1))*I(.5)}};
  for(auto&e:t)for(int s=1;s>=-1;s-=2) if(fabs(x-s*e.v)<1e-9){
    o=s>0?e.i:-e.i;
    return s*e.v;
  }
  fprintf(stderr,"snap %g\n",x);
  exit(1);
}
vector<M> group(vector<vector<double>> gens){
  vector<M> G;
  M e;
  for(int i=0;i<9;i++)e.d[i/3][i%3]=(i%4==0);
  auto fin=[](M&a){
    for(int i=0;i<9;i++)a.d[i/3][i%3]=snapv(a.d[i/3][i%3],a.m[i/3][i%3]);
};
  fin(e);
  G.push_back(e);
  for(size_t k=0;k<G.size();k++)for(auto&g:gens){
    M r;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
      r.d[i][j]=0;
      for(int l=0;l<3;l++)r.d[i][j]+=g[3*i+l]*G[k].d[l][j];
    }
    fin(r);
    bool nw=true;
    for(auto&a:G){
      double s=0;
      for(int i=0;i<9;i++)s+=fabs(a.d[i/3][i%3]-r.d[i/3][i%3]);
      if(s<1e-6){
        nw=false;
        break;
      }
    }
    if(nw)G.push_back(r);
  }
  G.erase(G.begin());
  for(auto&a:G){
    double tr=a.d[0][0]+a.d[1][1]+a.d[2][2];
    auto&d=a.d;
    double det=d[0][0]*(d[1][1]*d[2][2]-d[1][2]*d[2][1])-d[0][1]*(d[1][0]*d[2][2]-d[1][2]*d[2][0])+d[0][2]*(d[1][0]*d[2][1]-d[1][1]*d[2][0]);
    a.refl=det<0&&fabs(tr-1)<1e-9;
    if(a.refl){ // (1-g)=2nn^T ; take the row of largest diagonal
      int k=0;
      for(int i=1;i<3;i++)if(d[i][i]<d[k][k])k=i;
      I nk=rt((I(1)-a.m[k][k])*I(.5));
      for(int j=0;j<3;j++)a.n.x[j]=(I(k==j)-a.m[k][j])*I(.5)/nk;
    }
  }
  return G;
}
V ap(const M&g,V p){
  V r;
  for(int i=0;i<3;i++){
    r.x[i]=(I(i==0)-g.m[i][0])*p.x[0]+(I(i==1)-g.m[i][1])*p.x[1]+(I(i==2)-g.m[i][2])*p.x[2];
  }
  return r;
} // (1-g)p
int s_;
I powr(I r2){ // (r2)^{s/2}
  if(s_==0)return I(1);
  if(s_==1)return rt(r2);
  if(s_==2)return r2;
  return r2*rt(r2);
}
V C[3],E1,E2;
vector<M> G;
vector<vector<char>> fixes; // fixes[c][g]
double SG[128]; // sign orientation of normals towards the triangle
struct T2{
  double a[3],b[3];
}; // chart coords of vertices (dyadic, exact)
V pt(double a,double b){
  return C[0]+I(a)*E1+I(b)*E2;
}
long nbox;
int DM=19;
bool all=true;
bool excl(const T2&t){ // true: no critical point in t
  V p[3];
  for(int i=0;i<3;i++)p[i]=pt(t.a[i],t.b[i]);
  V P=hull(hull(p[0],p[1]),p[2]);
  I N=n2(P);
  int m=G.size();
  static vector<V> W(128);
  static vector<I> Q(128);
  for(int g=0;g<m;g++){
    W[g]=hull(hull(ap(G[g],p[0]),ap(G[g],p[1])),ap(G[g],p[2]));
    Q[g]=n2(W[g]);
  }
  I iN=inv(N);
  // corner tests
  for(int c=0;c<3;c++){
    int k=0;
    for(int g=0;g<m;g++)k+=fixes[c][g];
    if(!k)continue;
    double w2=0;
    for(int i=0;i<3;i++)w2=max(w2,n2(p[i]-C[c]).h);
    if(w2>0.35)continue;
    double wm=up(sqrt(w2));
    I PC=hull(hull(dot(p[0],C[c]),dot(p[1],C[c])),dot(p[2],C[c]));
    if(PC.l<=0)continue;
    I low=I(k)*I(PC.l)*iN*powr(I(N.l)/(I(4)*I(w2)));
    double hi=0;
    bool ok=true;
    for(int g=0;g<m;g++)if(!fixes[c][g]){
      if(Q[g].l<=0){
        ok=false;
        break;
      }
      I b=powr(N/Q[g])*I(wm)*(rt(iN)+I(2)/rt(Q[g]));
      hi=up(hi+b.h);
    }
    if(ok&&low.l>hi)return true;
  }
  // direction tests
  for(int k=0;k<12;k++){
    double th=k*M_PI/6,ca=cos(th),sa=sin(th);
    V v=I(ca)*E1+I(sa)*E2;
    I Pv=hull(hull(dot(p[0],v),dot(p[1],v)),dot(p[2],v));
    double hi=0;
    bool ok=true;
    for(int g=0;g<m&&ok;g++){
      if(G[g].refl&&Q[g].l<=1e-3){
        I z=hull(hull(dot(G[g].n,p[0]),dot(G[g].n,p[1])),dot(G[g].n,p[2])),nv=dot(G[g].n,v);
        if(SG[g]<0){
          z=-z;
          nv=-nv;
        }
        double zm=z.h;
        if(zm<=0){
          ok=false;
          break;
        }
        I X=N*nv-Pv*I(0,zm);
        if(X.l<=0){
          ok=false;
          break;
        } // term <= -(N/(4 z^2))^{s/2} X/(N z), decreasing in 1/z
        I tt=powr(I(N.l)/(I(4)*sq(I(zm))))*I(X.l)/(N*I(zm));
        hi=up(hi-tt.l);
    } else {
        if(Q[g].l<=0){
          ok=false;
          break;
        }
        V mv=ap(G[g],v);
        I b=powr(N/Q[g])*(Pv*iN-dot(W[g],mv)*inv(Q[g]));
        hi=up(hi+b.h);
      }
    }
    if(ok&&hi<0)return true;
  }
  return false;
}
void deriv(I a,I b,I g[2],I H[3]){
  V P=C[0]+a*E1+b*E2;
  I N=n2(P),iN=inv(N);
  V e[2]={E1,E2};
  I na[2]={dot(P,E1),dot(P,E2)};
  int A[3]={0,0,1},B[3]={0,1,1};
  g[0]=g[1]=H[0]=H[1]=H[2]=I(0);
  for(auto&k:G){
    V W=ap(k,P);
    I Q=n2(W),iQ=inv(Q);
    V w[2]={ap(k,E1),ap(k,E2)};
    I q[2]={dot(W,w[0]),dot(W,w[1])};
    I L[2]={na[0]*iN-q[0]*iQ,na[1]*iN-q[1]*iQ};
    I f=powr(N*iQ);
    for(int i=0;i<2;i++)g[i]=g[i]+f*L[i];
    for(int j=0;j<3;j++){
      int u=A[j],v=B[j];
      I Lab=dot(e[u],e[v])*iN-I(2)*na[u]*na[v]*sq(iN)-dot(w[u],w[v])*iQ+I(2)*q[u]*q[v]*sq(iQ);
      H[j]=H[j]+f*(I(s_)*L[u]*L[v]+Lab);
    }
  }
}
void run(const char*nm,size_t expected,vector<vector<double>> gens,V c1,V c2,V c3){
  G=group(gens);
  C[0]=c1;
  C[1]=c2;
  C[2]=c3;
  E1=c2-c1;
  E2=c3-c1;
  fixes.assign(3,vector<char>(G.size(),0));
  for(int c=0;c<3;c++)for(size_t g=0;g<G.size();g++){
    V w=ap(G[g],C[c]);
    double s=0;
    for(int i=0;i<3;i++)s=max(s,max(fabs(w.x[i].l),fabs(w.x[i].h)));
    fixes[c][g]=s<1e-9;
  }
  V cen=pt(1/3.,1/3.);
  int nr=0;
  for(size_t g=0;g<G.size();g++)if(G[g].refl){
    nr++;
    SG[g]=dot(G[g].n,cen).l>0?1:-1;
  }
  // no mirror of G and no axis may enter the open triangle: checked by sign of n.c at corners
  for(size_t g=0;g<G.size();g++)if(G[g].refl)for(int c=0;c<3;c++){
    I z=dot(G[g].n,C[c]);
    double y=SG[g]*(z.l+z.h)/2;
    if(y<-1e-9){
      printf("mirror cuts triangle\n");
      exit(1);
    }
  }
  vector<T2> cur={T2{{0,1,0},{0,0,1}}},left;
  nbox=0;
  int depth=0;
  for(;depth<=DM;depth++){
    vector<T2> nx;
    for(auto&t:cur){
      nbox++;
      if(excl(t))continue;
      if(depth==DM){
        left.push_back(t);
        continue;
      }
      double a[3],b[3];
      for(int i=0;i<3;i++){
        a[i]=(t.a[(i+1)%3]+t.a[(i+2)%3])/2;
        b[i]=(t.b[(i+1)%3]+t.b[(i+2)%3])/2;
      }
      nx.push_back(T2{{a[0],a[1],a[2]},{b[0],b[1],b[2]}});
      for(int i=0;i<3;i++)nx.push_back(T2{{t.a[i],a[(i+1)%3],a[(i+2)%3]},{t.b[i],b[(i+1)%3],b[(i+2)%3]}});
    }
    if(depth<DM)cur=nx;
  }
  // cluster
  struct K{
    double a,A,b,B;
    int n;
};
  vector<K> cl;
  for(auto&t:left){
    K k{*min_element(t.a,t.a+3),*max_element(t.a,t.a+3),*min_element(t.b,t.b+3),*max_element(t.b,t.b+3),1};
    for(size_t i=0;i<cl.size();){
      K&c=cl[i];
      double e=ldexp(2.0,-DM); // neighbouring clusters are joined
      if(c.a<=k.A+e&&k.a<=c.A+e&&c.b<=k.B+e&&k.b<=c.B+e){
        k.a=min(k.a,c.a);
        k.A=max(k.A,c.A);
        k.b=min(k.b,c.b);
        k.B=max(k.B,c.B);
        k.n+=c.n;
        cl.erase(cl.begin()+i);
        i=0;
    } else i++;
    }
    cl.push_back(k);
  }
  printf("%s: order %zu, %d mirrors, %ld triangles tested, %zu cluster%s\n",nm,G.size()+1,nr,nbox,cl.size(),cl.size()==1?"":"s");
  if(cl.size()!=expected){
    puts("   unexpected number of clusters");
    all=false;
  }
  for(auto&k:cl){
    double x=(k.a+k.A)/2,y=(k.b+k.B)/2;
    I g[2],H[3];
    for(int it=0;it<30;it++){
      deriv(I(x),I(y),g,H);
      double h0=(H[0].l+H[0].h)/2,h1=(H[1].l+H[1].h)/2,h2=(H[2].l+H[2].h)/2,D=h0*h2-h1*h1,g0=(g[0].l+g[0].h)/2,g1=(g[1].l+g[1].h)/2;
      x-=(h2*g0-h1*g1)/D;
      y-=(h0*g1-h1*g0)/D;
    }
    // Krawczyk on box = cluster hull enlarged (also contains Newton point)
    double pad=ldexp(2.0,-DM);
    I X(min(k.a,x)-pad,max(k.A,x)+pad),Y(min(k.b,y)-pad,max(k.B,y)+pad);
    I gg[2],HH[3],g0[2],H0[3];
    deriv(X,Y,gg,HH);
    deriv(I(x),I(y),g0,H0);
    double h0=(H0[0].l+H0[0].h)/2,h1=(H0[1].l+H0[1].h)/2,h2=(H0[2].l+H0[2].h)/2,D=h0*h2-h1*h1;
    I R[3]={I(h2/D),I(-h1/D),I(h0/D)};
    I dX=X-I(x),dY=Y-I(y);
    I a=I(1)-(R[0]*HH[0]+R[1]*HH[1]),b=-(R[0]*HH[1]+R[1]*HH[2]),c=-(R[1]*HH[0]+R[2]*HH[1]),d=I(1)-(R[1]*HH[1]+R[2]*HH[2]);
    I KX=I(x)-(R[0]*g0[0]+R[1]*g0[1])+a*dX+b*dY,KY=I(y)-(R[1]*g0[0]+R[2]*g0[1])+c*dX+d*dY;
    bool in=KX.l>X.l&&KX.h<X.h&&KY.l>Y.l&&KY.h<Y.h;
    I det=HH[0]*HH[2]-sq(HH[1]);
    V P=pt(x,y);
    double q[3],nn=0;
    for(int i=0;i<3;i++){
      q[i]=(P.x[i].l+P.x[i].h)/2;
      nn+=q[i]*q[i];
    }
    nn=sqrt(nn);
    double wide=max(X.h-X.l,Y.h-Y.l);
    bool good=in&&wide<1e-4&&(det.l>0||det.h<0);
    all=all&&good;
    printf("   near (%.6f, %.6f, %.6f): %s, Hessian determinant %s\n",fabs(q[0]/nn),q[1]/nn,q[2]/nn,good?"exactly one critical point in a rectangle of width < 0.0001":"NOT PROVED",det.l>0?"positive":det.h<0?"negative":"undecided");
  }
  fflush(stdout);
}
int main(int ac,char**av){
  if(ac>2)DM=atoi(av[2]);
  s_=ac>1?atoi(av[1]):1;
  if(s_<0||s_>3||DM<1||DM>24)return 2;
  double r=sqrt(5.0);
  PHI=(I(1)+I(dn(r),up(r)))*I(.5);
  double f=(1+r)/2;
  vector<double> P={0,1,0,0,0,1,1,0,0},D={1,0,0,0,-1,0,0,0,-1},J={-1,0,0,0,-1,0,0,0,-1},R4={0,-1,0,1,0,0,0,0,1},S={0,1,0,1,0,0,0,0,1},R5={(f-1)/2,f/2,-.5,-f/2,.5,(f-1)/2,.5,(f-1)/2,f/2};
  auto v=[](I a,I b,I c){
    V r;
    r.x[0]=a;
    r.x[1]=b;
    r.x[2]=c;
    return r;
};
  V z=v(I(0),I(0),I(1)),d1=v(I(.5),I(.5),I(.5)),d2=v(I(-.5),I(.5),I(.5)),e=v(I(0),I(.75),I(.75));
  I k(.5);
  V i5=v(I(0),k,k*PHI),i3=v(k*(PHI-I(1)),I(0),k*PHI);
  run("T",4,{P,D},z,d1,d2);
  run("T_h",2,{P,D,J},z,e,d1);
  run("T_d",1,{P,D,S},z,d1,d2);
  run("O",4,{P,R4},z,e,d1);
  run("O_h",1,{P,R4,J},z,e,d1);
  run("I",4,{P,D,R5},z,i5,i3);
  run("I_h",1,{P,D,R5,J},z,i5,i3);
  puts(all?"plane: ALL PROVED":"plane: NOT ALL PROVED");
  return all?0:1;
}
