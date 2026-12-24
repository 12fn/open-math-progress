// Bounds that hold for ALL b=sqrt(B) in (0,b0]. See shoes-every-n.md, Section 7. No arguments.
#include "loc.h"
static const I one(1.0);
static const D dt=1.0/512; // exact
// lower bound, uniform in b<=b0, of Y_a where a=al*b, the other large colour is xi*b, ordinary square sum b^2 (blanks allowed). div: lower bound of Y_a/al^2
D YU(D al0,I al,I xi,D b0,bool div){ I g=one-(al+xi)*I(b0); if(!(g.lo()>.5)) return 0; I q=one-al*I(b0); D S=0,prev=0; I alh(al.hi());
  for(int i=0;i<6*512;i++){ D t0=i*dt,t1=(i+1)*dt; I T1(t1),T0(t0);
    I P0=expm((alh+I(xi.hi()))*T1/I(g.lo())), PM=expm(alh*T1/I(q.lo())); D val[2];
    for(int s=0;s<2;s++){ I om=T1/I(g.lo()); om=I(om.hi()); if(s) om=I((om+I(xi.hi())).hi()); I w=om*I(b0); D v;
      // second exponential at t0 with omega(t0) (smaller), first at t1: g_k is evaluated at w=b*omega(tau), tau in the cell
      I om0=T0/I(g.lo()); om0=I(om0.lo()); if(s) om0=I((om0+I(xi.hi())).lo());
      if(div){ I dn=one-(alh+om)*I(b0); I e=expm(T1*(alh+om)/I(dn.lo())); v=(I(2.0)*T0*I(e.lo())).lo(); }
      else { I e1=expm((T1+I(b0))*om/(one-w)), e2=expm(T0*(I(al0)+om0)); v=(I(2.0)*(I(e1.lo())-I(e2.hi()))).lo(); }
      val[s]=std::max(v,0.0); }
    val[1]=std::min(val[1],val[0]);
    // P0*G0+(PM-..)G1 : words without x have mass g^k, words with x have mass >= q^k(1-e^{-xi tau})
    I m1=PM*pos(one-expm(xi*T0)); D a=(I(P0.lo())*I(val[0])+I(m1.lo())*I(val[1])).lo(); if(i==0)a=std::max(a,0.0);
    S+=-(I(a)*I(dt)).lo(); if(a>prev) S+=(I(a)-I(prev)).hi()*b0; prev=a; }
  D r=std::max(-S,0.0); return div?r:(I(al0)*I(r)).lo(); }
D X(D c){ I s=sq(I(c)); return (s/(one+s)).hi(); }
bool U1(D c0,D c1,D b0,D d,long&n){ // single special colour: X-Y<d on [c0,c1]
  D c=c0; while(c<c1){ D Y=YU(c,I(c),I(0.0),b0,false); D st=.08; bool ok=false; for(;st>1e-6;st*=.7){ if((I(X(c+st))-I(Y)).hi()<d){ok=true;break;} } n++; if(!ok){printf("U1 stuck at c=%.4f X %.4f Y %.4f\n",c,X(c),Y);return false;} c+=st*.999999; } return true; }
int main(int c,char**){ Up up; if(c!=1){fprintf(stderr,"certU takes no arguments\n");return 2;} D x0; int bad=0,done=0;
  D d10050=Dunif_best(10050,x0),d3000=Dunif_best(3000,x0),d2000=Dunif_best(2000,x0); printf("D_2000>=%.9f D_3000>=%.9f D_10050>=%.9f\n",d2000,d3000,d10050);
  long n1=0; bool r1=U1(.49,1.13,.004,d3000,n1)&&U1(2.35,4,.004,d3000,n1);
  for(D e1=.0184;e1>.004&&r1;e1/=1.005){ D e0=(e1/1.005)*(1-1e-12); for(int side=0;side<2&&r1;side++){ D c=side?2.35:.49,cM=side?4.0:1.13; while(c<cM){ // s=x/q in [c e0, c1 e1]
        I s0=I(c)*I(e0); D x=(s0/(one+s0)).lo(); D Y=Ylow(x,I(e1)*I(e1)); D st=.1; bool ok=false; for(;st>1e-6;st*=.7) if((I(X(((I(c+st)*I(e1))/I(e0)).hi()))-I(Y)).hi()<d3000){ok=true;break;} n1++; if(!ok){r1=false;printf("U1 direct stuck c=%g eps=%g\n",c,e1);break;} c+=st*.999999; } } }
  printf("U1 eps<=.0184: %s cells %ld\n",r1?"OK":"FAIL",n1); bad+=!r1; done++;
  // U2: |S|>=2 for b<=b0, boxes (x/b,h/b); s2 >= b^2(1+xi^2+hs^2)
  { D b0=.001,d=d2000,cmax=4.0; long nb=0,cn[5]={0}; D minr=9; struct Bx{D v[4];}; std::vector<Bx> Q{{{0,cmax,0,cmax}}}; bool ok=true;
    // rho table on xi-cells of 1/32 and S-cells (S=s2/b^2-1=xi^2+hs^2) handled directly
    while(!Q.empty()&&ok){ Bx z=Q.back();Q.pop_back(); nb++; if(nb>400000||(nb%5000==4999&&(printf("at %g %g %g %g n %ld %ld %ld\n",z.v[0],z.v[1],z.v[2],z.v[3],cn[2],cn[3],cn[4]),0))){ok=false;printf("U2 limit at %g %g %g %g\n",z.v[0],z.v[1],z.v[2],z.v[3]);break;} I xs(z.v[0],z.v[1]),hs(z.v[2],z.v[3]); I As=sq(xs)+sq(hs); I Xh=I(As.hi())/(one+I(As.hi())); D wx=xs.hi()-xs.lo(),wh=hs.hi()-hs.lo();
      if(Xh.hi()<d){cn[0]++;continue;} if(As.lo()>=16){cn[1]++;continue;} // c>=4: D<=4/c^2-1/(1+c^2)<=0.1912
      if(wx<=.13&&wh<=.13){ D Y=-(-YU(xs.lo(),I(xs.lo()),I(hs.lo()),b0,false)-YU(hs.lo(),I(hs.lo()),I(xs.lo()),b0,false)); if((Xh-I(Y)).hi()<d){cn[2]++;continue;}
        // no colour of S below hs.hi: X_a<Y_a for al in (0,hs.hi]; s2/b^2 in 1+As ; the ordinary part (rest of S included) has square sum B'<=s2-x^2-a^2 -> rescale b'=b*sqrt(1+hs^2)
        if(hs.hi()<1.2){ I r=isqrt(one+sq(I(hs.hi()))); I s2=one+As; D b1=(I(b0)*r).hi(); // in units b'=r b (r at its upper end; blanks allow a larger ordinary bound)
          I xi=xs/I(r.hi()); D top=0; for(D tt=.03;tt<.7;tt+=.03){ if((I(YU(0,I(0.0,tt),xi,b1,true))*I((s2/sq(I(r.hi()))).lo())).lo()>1.0) top=tt; else break; } bool good=top>0; D a=top,A=(I(hs.hi())/I(r.hi())).hi(); int it=0;
          while(good&&a<A&&it++<60){ D y=YU(a,I(a),xi,b1,false); D a1=isqrt(I(y)*I((s2/sq(I(r.hi()))).lo())).lo()*(1-1e-12); if(a1<=a*1.01) good=false; a=a1; } if(a<A) good=false;
          if(good){cn[3]++;continue;} }
        if(hs.lo()>xs.lo()){ D lo=(As*I(.5)).lo(),hi=((As+sq(xs))*I(.5)).hi(); int na=1+(int)((hi-lo)/(.1*lo)); bool g=true; for(int i=0;i<na&&g;i++){ I a(lo+(hi-lo)*i/na-1e-12,lo+(hi-lo)*(i+1)/na+1e-12); I h2=pos(As-a); D x1=isqrt(a).lo(),h1=isqrt(h2).lo(); D Y2=-(-YU(x1,I(x1),I(h1),b0,false)-YU(h1,I(h1),I(x1),b0,false)); if((Xh-I(Y2)).hi()>=d) g=false; } if(g){cn[4]++;continue;} } }
      if(std::max(wx,wh)<1e-4){ok=false;printf("U2 stuck %g %g\n",xs.lo(),hs.lo());break;}
      Bx p=z,q=z; int k=wx>=wh?0:2; D m=(z.v[k]+z.v[k+1])/2; p.v[k+1]=m;q.v[k]=m; Q.push_back(p);Q.push_back(q); }
    printf("U2 b0=%g: %s boxes %ld [X %ld, c>=4 %ld, Y %ld, rho %ld, split %ld]\n",b0,ok?"OK":"FAIL",nb,cn[0],cn[1],cn[2],cn[3],cn[4]); bad+=!ok; done++; (void)minr; }
  // U0: m=1 against D_2: X-Y(x,1)<D_2 for every x
  { D d2=Dunif_best(2,x0),r; long cn=0; bool ok=cover(I(1.0),d2,1.0,0,r,cn,1e-9); printf("U0 m=1, D_2>=%.6f: %s cells %ld\n",d2,ok?"OK":"FAIL",cn); bad+=!ok; done++; }
  // U3 (Lemma L): b<=.0184, c in [1.1,2.4], rho in (0,1]
  { D b0=.0184,Dt=1.0/32; I B(b0); D worst=0; for(int ic=0;ic<26;ic++){ I cc(1.1+ic*.05-1e-9,1.1+(ic+1)*.05+1e-9); for(int ir=0;ir<100;ir++){ I r(ir/100.0,(ir+1)/100.0+1e-9); I S(0.0),H0; r=I(r.lo(),std::min(r.hi(),1.0)); I rr=pos(one-sq(r));
      for(int i=0;i<40*32;i++){ D t0=i*Dt; I s=I(t0+Dt)+I(6.0)*B; I h=(r.hi()>0)?pos(one-expm(I(r.hi())*I(t0)))/I(r.hi()):I(t0); I e=expm((cc+r)*I(t0)+rr*sq(I(h.lo())));
        I H=(I(4.0)*sq(sq(s))*(cc+I(1.41421357)*r+I(2.0)*s*rr)+I(6.0)*s*s*s)*e; if(i==0)H0=H; S=S+H; }
      // tail t>=40: H<=(4 s^4(2.4+1.42+2s)+6s^3) e^{-1.1t}, decreasing, < 1e-9 in total
      I tot=B*((I(Dt)+B)*S+I(5.0)*B*H0+I(1e-9)); I c2=one+sq(cc); I R=tot*c2*c2*c2/(I(24.0)*cc); worst=std::max(worst,R.hi()); } }
    printf("U3 b0=%g: %s ratio %.4f\n",b0,worst<1?"OK":"FAIL",worst); bad+=!(worst<1); done++; }
  // U4: Z/eps>0 for eps=1/sqrt(m)<=.01, c in [1.13,2.35]
  { D e0=.01,Dt=1.0/512; D worst=9; I E(0.0,e0); for(int ic=0;ic<122;ic++){ I cc(1.13+ic*.01-1e-9,1.13+(ic+1)*.01+1e-9); I q=one/(one+cc*E); // x=c q eps, q=1-x
      I S(0.0); D prev=0,var=0; for(int i=0;i<24*512;i++){ D sl=std::max(1.5,4.8-2.6*i*Dt); I t(i*Dt,(i+1)*Dt); I top=q*t; D a=1e9; int nw=8+(int)std::ceil(top.hi()*24); 
        for(int j=0;j<nw;j++){ D f0=(D)j/nw,f1=(D)(j+1)/nw; f0=f0*f0; f1=f1*f1; if(j==0)f0=0; if(j==nw-1)f1=1; // delta/top in [f0,f1], overlapping cells (rounded outward)
          I fr(std::max(f0-1e-12,0.0),std::min(f1+1e-12,1.0)); I del=fr*top, om=pos(one-fr)*top; I w=om*E,u=q*E*E,ku=top*E; I qw=q-w; I lw=one-w-u;
          // L=(1-w-u)^(k-1) in [exp(-t*(om+q eps)/(1-w-u)), exp(-(t-eps)(om+q eps))]
          I L(expm(I((t*(om+q*E)/lw).hi())).lo(),expm(I(std::max(((I(t.lo())-I(e0))*I(om.lo())).lo(),0.0))).hi()); I r=one/expm(I((top*E/lw).hi())); r=I(1.0,r.hi());
          I br=cc*q*om*(one-w)-r*(sq(om)+qw*q)+qw*(om+q*E)*top;
          I E2(expm(I((t*(cc*q+om)/(one-(cc*q+om)*E)).hi())).lo(),expm(I((t*(cc*q+om)).lo())).hi());
          I b2=qw*q-(cc*q+om)*del-top*q*E;   // ((x+w)(w-ku)+(q-w)u-ku*u)/eps^2
          I f=L*br+E2*b2+I(sl)*del; a=std::min(a,f.lo()); }
        // E delta <= eps q t^2/2
        I f=(I(a)-I(sl)*E*q*sq(t)*I(.5)); I wt=(t+E)*I(expm(I((cc*t).hi())).lo(),expm(I((cc*t*q).lo())).hi()); D v=(wt*I(f.lo())).lo(); S=S+I(v)*I(Dt); if(v>prev) S=S-I(e0)*(I(v)-I(prev)); prev=v; }
      // end cell: last v may be negative: theta_N*a_N >= -eps|a_N|; tail t>=24: |f|<=4.8t^2, weight<=(t+.01)e^{-1.1t}: total < 1e-5
      S=S-I(e0)*I(std::fabs(prev))-I(1e-5); worst=std::min(worst,(cc*q*S).lo()); if(!((cc*q*S).lo()>0)) printf("U4 c=%.3f value %.4f\n",cc.lo(),(cc*q*S).lo()); }
    printf("U4: %s min Z/eps >= %.4f\n",worst>0?"OK":"FAIL",worst); bad+=!(worst>0); done++; }
  return finish("certU, parts U0 to U4",done,5,bad); }
