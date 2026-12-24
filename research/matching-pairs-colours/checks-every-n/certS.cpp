// Excludes |S|>=2: see shoes-every-n.md, Section 3.   usage: see main
#include "loc.h"
#include <map>
static const I one(1.0);
// lower bound of the probability that the first match has colour a, when one other colour has weight x and the others (total g=1-a-x, blanks allowed) have square sum <= B.
// If div, returns a lower bound of Y_a/a^2.
// one-sided powers of numbers >= 0 (rounding mode is upward)
inline D pu(D a,int k){ D r=1; while(k){ if(k&1) r=r*a; k>>=1; if(k) a=a*a; } return r; }
inline D pd(D a,int k){ D r=1; while(k){ if(k&1) r=-((-r)*a); k>>=1; if(k) a=-((-a)*a); } return r; }
// lower bounds: g_k(w)=(1-w)^k(2-w)-(q-w)^k(1+q-w) at w; gkdiv: g_k(w)/a, using x^k-y^k>=k(x-y)y^(k-1)
inline D gklo(D w,I q,int k){ D A=std::max(-(w-1.0),0.0),C=std::max((q-I(w)).hi(),0.0); D A1=-(-1.0-A), C1=1.0+C; D up=pu(C,k)*C1, dn=-((-pd(A,k))*A1); return std::max(-(up-dn),0.0); }
inline D gkdivlo(D w,I q,int k){ D C=std::max((q-I(w)).lo(),0.0); D r=-(pd(C,k)*(-(D)(k+1))); if(k>0) r=-(-r-(-(pd(C,k-1)*(-(D)k)))); return r; }
// Sum over words of k right draws without a: total mass M^k, M=1-a; mass g^k has no x.  term = M^k G1 + g^k (G0-G1).
D Yone(I a,I x,I B,bool div){ I q=pos(one-a),M=q,g=pos(one-a-x); if(g.hi()<=0) return 0; if(g.lo()<=0||M.lo()<=0) return 0;
  I gb=I(std::min((B/g).hi(),g.hi())); I r=pos(g-gb), xr=x+r; r=I(r.lo()); xr=I(xr.lo()); // lower ends are enough: used for lower bounds of f
  I g1=g/M; I p0(1.0),pM(1.0),fk(1.0); I ra=I(std::max((one-B/(I(g.lo())*I(g.lo()))).lo(),0.0)); I fp(1.0); D S=0; I pk(1.0),rk(1.0);
  int K=(int)(7/std::sqrt(std::max(x.lo()*x.lo()+a.lo()*a.lo()+B.hi(),1e-12)))+4;
  for(int k=0;k<K;k++){ D G0,G1; I m0(0.0); 
    if(k>0) m0=pos(g-g*fk); D w0=m0.hi(); G0=div?gkdivlo(w0,q,k):gklo(w0,q,k);
    if(k==0||x.hi()<=0) G1=G0; else { D f=fp.lo(); // (1-beta)^(k-1) <= quotient
      I num=pos(pk-rk),den=pos(pM-p0); if(den.hi()>0){ D f2=(num.lo()>0)?(num/I(std::max(den.hi(),1e-300))).lo():0; f=std::max(f,std::min(f2,1.0)); }
      I W=I(x.hi())+pos(g-g*I(f)); D w1=std::min(W.hi(),q.hi()); G1=std::min(div?gkdivlo(w1,q,k):gklo(w1,q,k),G0); }
    I t=I(pM.lo())*I(G1)+I(p0.lo())*pos(I(G0)-I(G1)); S+=-t.lo();
    p0=p0*g; pM=pM*M; fp=fk; fk=fk*ra; pk=pk*xr; rk=rk*I(r.lo()); }
  I R=I(std::max(-S,0.0)); if(!div) R=I(a.lo())*R; return R.lo(); }
D Y2(I x,I h,I B){ return -(-Yone(x,h,B,false)-Yone(h,x,B,false)); }
// rho table: for x in cell i, s2 in cell j, every a<=rho has a^2/s2 < Y_a
static const D dx=.02,ds=.02; static const int imin=-690; // cell imin covers x in [0,e^(689*-.02)]
 std::map<std::pair<int,int>,D> tab;
D cellrho(int i,int j){ auto key=std::make_pair(i,j); auto it=tab.find(key); if(it!=tab.end()) return it->second;
  I x(i<=imin?0.0:std::exp(i*dx)*(1-1e-12),std::exp((i+1)*dx)*(1+1e-12)),s2(std::exp(j*ds)*(1-1e-12),std::exp((j+1)*ds)*(1+1e-12)); if(x.h>1)x.h=1;
  auto Bup=[&](D a0){ return I((s2-sq(x)-sq(I(a0))).hi()); };
  D top=std::sqrt(s2.lo())*0.01,a=0; // first cell [0,top]: Y_a/a^2 bound; then cells [a,a1] with Y_a >= Y at the lower end (Blanking, Section 2)
  if((I(Yone(I(0.0,top),x,Bup(0),true))*I(s2.lo())).lo()>1.0){ a=top; while(a<1){ I B=Bup(a); if(B.hi()<=0){a=1;break;} D Y=Yone(I(a),x,B,false); D a1=isqrt(I(Y)*I(s2.lo())).lo()*(1-1e-12); if(a1<=a*1.01) break; a=std::min(a1,1.0); } }
  tab[key]=a; return a; }
D rho(I x,I s2){ int i0=x.lo()<=1e-6?imin:std::max(imin,(int)std::floor(std::log(x.lo())/dx-1e-9)),i1=x.hi()<=1e-6?imin:std::max(imin,(int)std::floor(std::log(x.hi())/dx+1e-9)),j0=(int)std::floor(std::log(s2.lo())/ds-1e-9),j1=(int)std::floor(std::log(s2.hi())/ds+1e-9);
  if((i1-i0+1)*(j1-j0+1)>60) return 0; D r=2; for(int i=i0;i<=i1;i++)for(int j=j0;j<=j1;j++) r=std::min(r,cellrho(i,j)); return r; }
struct Bx{ D v[6]; };
int run(int n,D d,D bmin,long lim){ if(n>0&&d==0){D x0; d=Dunif_best(n,x0);} 
  D cmax=4; while(!((I(4.0)/sq(I(cmax))-one/(one+sq(I(cmax)))).hi()<d)) cmax+=.05;
  // boxes in (x/b, h/b, b) , b=sqrt B. A<=cmax^2 B.  b split first into cells of ratio 1.1
  if(n>0&&!((sq(I(bmin))*I(n+1.0)*(one+sq(I(cmax)))).hi()<=1)){printf("FAIL n=%d bmin=%g is too large\n",n,bmin);return 1;}
  long nb=0,cnt[8]={0}; D worst=0; std::vector<Bx> Q; D bt=1; while(bt>bmin){ D bl=std::max(bt/1.12,bmin); Q.push_back({{0,cmax,0,cmax,bl,bt}}); bt=bl; }
  
  while(!Q.empty()){ Bx z=Q.back();Q.pop_back(); ++nb; if(nb>lim){printf("FAIL n=%d limit %ld %ld %ld %ld %ld %ld\n",n,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],cnt[5]);return 1;} I b(z.v[4],z.v[5]),xs(z.v[0],z.v[1]),hs(z.v[2],z.v[3]);
    I x=xs*b,h=hs*b,B=sq(b); I As=sq(xs)+sq(hs); D Xh=(I(As.hi())/(one+I(As.hi()))).hi();
    if(Xh<d){cnt[0]++;continue;}
    if(As.lo()>cmax*cmax){cnt[1]++;continue;}
    if((x+h).lo()>=1){cnt[1]++;continue;} I g=pos(one-x-h); if(b.lo()>g.hi()){cnt[1]++;continue;}
    if(x.hi()>1)x=I(std::min(x.lo(),1.0),1.0); if(h.hi()>1)h=I(std::min(h.lo(),1.0),1.0);
    D wx=z.v[1]-z.v[0],wh=z.v[3]-z.v[2],wb=(z.v[5]-z.v[4])/z.v[4]; bool small=wx<.3&&wh<.3; 
    if(small){
      D u=(I(Xh)-I(Y2(I(x.lo()),I(h.lo()),I(B.hi())))).hi(); if(u<d){cnt[4]++;worst=std::max(worst,u);continue;}
      auto feasible=[&](D r)->bool{ I hx=sq(I(hs.lo()))/sq(I(std::max(xs.hi(),1e-9))); int m0=std::max(1,(int)std::ceil(hx.lo()-1e-9)); D m1=n-1; if(r>0) m1=std::min(m1,std::floor((sq(I(h.hi()))/sq(I(r))).hi()));
        for(int m=m0;m<=m1;m++){ D zz=m==1?h.hi():(I(h.hi())*isqrt(I((D)m))).hi(); if(r>0&&m>1) zz=std::min(zz,(sq(I(h.hi()))/I(r)).hi()); D Tq=(one-I(x.hi())-I(zz)).lo(); if(Tq<=0||(B*I((D)(n-m))).hi()>=(I(Tq)*I(Tq)).lo()) return true; } return false; };
      if(n>0&&!feasible(0)){cnt[3]++;continue;}
      I s2=sq(x)+sq(h)+B; D r=rho(x,s2); if(h.hi()<r||x.hi()<r){cnt[2]++;continue;}
      if(n>0&&!feasible(r)){cnt[3]++;continue;}
      if(hs.lo()>xs.lo()&&wx<.2&&wh<.2){ I al=As*I(.5),ah=(As+sq(xs))*I(.5); D lo=al.lo(),hi=ah.hi(); int na=1+(int)((hi-lo)/(.12*lo)); bool ok=true; for(int i=0;i<na&&ok;i++){ I a(lo+(hi-lo)*i/na-1e-12,lo+(hi-lo)*(i+1)/na+1e-12); I x1=isqrt(a)*b,h1=isqrt(pos(As-a))*b; if((I(Xh)-I(Y2(I(x1.lo()),I(h1.lo()),I(B.hi())))).hi()>=d) ok=false; } if(ok){cnt[5]++;continue;} }
    }
    Bx p=z,q=z; int k=(wb*1.5>wx&&wb*1.5>wh)?4:(wx>=wh?0:2); D m=(z.v[k]+z.v[k+1])/2; p.v[k+1]=m;q.v[k]=m; if(std::max(std::max(wx,wh),wb)<1e-4){printf("STUCK n=%d x/b %g h/b %g b %g\n",n,z.v[0],z.v[2],z.v[4]);return 1;} Q.push_back(p);Q.push_back(q); }
  printf("OK n=%d d=%.6f bmin=%g cmax=%.2f boxes=%ld [X %ld, triv %ld, rho %ld, sum %ld, Y %ld, split %ld]\n",n,d,bmin,cmax,nb,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4],cnt[5]);  fflush(stdout); return 0; }
// usage: certS d bmin n1 n2 step     d=0: the lower bound of D(p(n,x0)) for each n; d=-N: that of D(p(N,x0)); d>0: d itself.   certS d bmin 0 0 1 : no sum constraint, that is every n
int main(int c,char**v){ Up up; if(c!=6){fprintf(stderr,"usage: certS d bmin n1 n2 step\n");return 2;} D d=num(v[1]),bmin=num(v[2]); int a=arg(v[3]),b=arg(v[4]),st=arg(v[5]); bool every=a==0&&b==0;
  if((every&&d==0)||!(bmin>0&&bmin<1)||d>=1||(d<0&&d>-2)){fprintf(stderr,"bad arguments\n");return 2;} long want=every?1:cases(a,b,st),done=0,bad=0; if(d<0){ D x0; d=Dunif_best((int)(-d),x0); } for(int n=a;n<=b;n+=st){ bad+=run(n,d,bmin,20000000); done++; } return finish("certS",done,want,bad); }
