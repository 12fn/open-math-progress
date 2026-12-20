#include "../intervals.h"
#include <cstdlib>
int LOMIN=20;
#include <vector>

// All quadratures use box bounds. See proof.md for the formulas.
// tau encloses either sign of the combined tails |h|>=12.
const I tau(-1,1);
struct Cell {I h,t,u,g,p,q,x,y;};
struct Outcome {I margin, gap, err, J, V, nr;};
Outcome verifyBox(I a,I delta,bool second,int grid){
    I b=mx(a,I(1)/50);
    // All inverse powers use the capped parameter b for sign errors.
    I D=(1-a)/2-delta*sq(a), N=D+sq(a), M=D-sq(a);
    I bounds=(1-b)/2/sq(b)+1-delta;
    int lo=max(LOMIN,int(bounds.l/unit));
    I m= a.l<=unit/50 ? I(1250) : mx(18,bounds-2).up();
    assert(m.h>=18*unit);
    I z=tau, zh=tau, zhu=tau, zu2=tau;
    I mass[2]={tau,tau}, t2[2]={tau,tau}, corr=tau, mag=tau, flip[2]={tau,tau}, small=tau;
    std::vector<Cell> cells;
    for(int j=-12*grid;j<12*grid;++j){
        I h=hull(I(j)/grid,I(j+1)/grid), v=a*h;
        if(v.h < -unit/2) continue;
        I w=mx(v,I(-1)/2);
        I u=h/(1+w),t=mx(-1,mn(1,w/(1+w)));
        I g=ex(-sq(h)/2-delta*w-D*loss(w)*sq(h))/grid;
        if(v.l < -unit/2) g=hull(0,g);
        I p=g*ex(sq(t)/2);
        I q=p*ex(mn(0,-1/(2*b)-h));
        // For the cap b>a, |h|<=12 implies -1/(2b)-h < 0.
        I x=1-a+2*w, y=1+a+2*w;
        cells.push_back({h,t,u,g,p,q,x,y});
        z=z+g; zh=zh+g*h; zhu=zhu+g*h*u; zu2=zu2+g*sq(u);
        for(int l=0;l<2;++l){
            I fac=(l?ab(x):I(1));
            mass[l]=mass[l]+p*fac;
            t2[l]=t2[l]+p*fac*sq(u);
            flip[l]=flip[l]+q*(l?y:I(1));
        }
        // (exp(t^2/2)-1)/t^2 belongs to [1/2,13/20].
        corr=corr+g*t*sq(u)*hull(I(1)/2,I(13)/20);
        mag=mag+p*h*u;
        small=small+p*mx(0,-x);
    }
    // The small-x correction in the marked mean and the error term
    // vanish on the grid if a <= 1/50. Tail tau also covers rho^4.
    I smallScaled=small/sq(b);
    I mu=zh/z;
    // Boundary term at h=-1/(2a), divided by a.
    I bd=tau;
    if(a.h>=unit/25) {
        assert(a.l>0);
        I arg=delta/2-(I(1)/8+D*loss(I(-1)/2)/4)/sq(a);
        bd=ex(arg)/a;
    }
    I raw=(-delta*z+bd-zhu)/(1+D); // integral t g/a^2
    I mean0=(raw+corr)/mass[0];
    I mean1=((1-a)*(raw+corr)+2*mag+hull(-2*smallScaled,0))/mass[1];
    I ell=zhu/z-mu*a*raw/z;
    I ar=(1-a)/2+a*mu;
    assert(ar.l>0 && ell.l>unit/2 && ab(mu).h<unit);
    I ratio=(N*ell/ar).up();
    I mmax=mx(ab(mean0),ab(mean1)).up();
    I smax=mx(t2[0]/mass[0],t2[1]/mass[1]).up();
    I U=(M*mmax).up(), v=(sq(a)*mmax).up();
    I J=(M*mx(ab((mean0+mean1)/2),ab(second?mean1:mean0))).up();
    I V=(M*mx((t2[0]/mass[0]+t2[1]/mass[1])/2,
              second?t2[1]/mass[1]:t2[0]/mass[0])).up();
    I P=(U*v).up(), H=J+v;
    I K=(ex(J)*mx(sq(J)/2,P)).up(), L=(ex(H)*mx(sq(H)/2,P)).up();
    I tail2=(sq(ex(U))*(ex(V)-1-V)).up();
    I diff=mx(flip[0]/mass[0],flip[1]/mass[1]).up();
    assert((m*diff/2).h<=unit);
    I e1=ab(sq(a)*raw/z).up(), e2=(sq(a)*zu2/z).up();
    I e3=tau,f2=tau,f3=tau,f4=tau,s2=tau,s3=tau;
    I testP=tau,testQ=tau;
    I one[3]={tau,tau,tau}, two[3]={tau,tau,tau};
    for(auto [h,t,u,g,p,q,x,y] : cells){
        I f=(h-mu)/ell;
        I ft=f*u;
        I ft2=g*ft*t;
        s2=s2+ft2; s3=s3+ft2*t;
        f2=f2+ab(ft2); f3=f3+ab(ft2*t); f4=f4+ab(ft2*sq(t));
        e3=e3+g*ab(t)*sq(t);
        // Factors for F divided by rho R=3/(2a). Pull rho out of the minus factor.
        I fp=ab(f)*2/3, fq=ab(1+a*(h+mu))*2/(3*b*ell);
        testP=testP+p*fp; testQ=testQ+q*fq;
        I k=mn(1,sq(t)+(1-sq(t))*sq(a)*(2*ab(t)*mmax+(1+2*ab(t))*smax)).up();
        I va=q*power(k,(lo-3)/2);
        I vb=q*((k+diff).h>unit?ex(m*diff/2):power(k+diff,(lo-4)/2));
        I factor[]={1,y,fq};
        for(int j=0;j<3;++j) {
            one[j]=one[j]+va*factor[j];
            two[j]=two[j]+vb*factor[j];
        }
    }
    s2=ab(s2/z).up(); s3=ab(s3/z).up();
    f2=(f2/z).up(); f3=(f3/z).up(); f4=(f4/z).up(); e3=(e3/z).up();
    auto norm=[&](I w,I x,I y){return root(sq(w)+V*sq(x)+tail2*sq(y)).up();};
    I C=norm(J*e1+K*e2,e1+H*e2+L*e3,e2);
    I E=norm(e1+J*e2+K*e3,e2+H*e3+L*e3,e3);
    I A=norm(J+K*f2,1+H*s2+L*f3,f2);
    I B=norm(J*s2+K*f3,s2+H*s3+L*f4,f3);

    I X=(mx(mass[0],testP)/z).up(), Y=X+(mx(flip[0],testQ)/z).up();
    auto pairMass=[&](I *r){return mx(r[0],r[2])/z;};
    auto restMass=[&](I *r){return mx(r[0]/mass[0],r[1]/mass[1]);};
    I error=2*m*(small/mass[1])*sq(X)+2*X*pairMass(one)+sq(X)*m*restMass(one)
       +sq(2*pairMass(two)+Y*m*restMass(two))/2;
    I r=(3/(2*b)).up();
    I err=error.up(), err1=(err*r).up(), err2=(err1*r).up();
    I W0=root(ex(-(V+sq(J))/2)-sq(V)/2).low();
    assert(W0.l>C.h && W0.l>B.h);
    // Normalize by sqrt(E W). Its lower bound is W0.
    I c=C/W0,d=E/W0,aa=A/W0,bb=B/W0;
    I eps=err/sq(W0), eps1=err1/sq(W0), eps2=err2/sq(W0);
    I Z0=sq(1-c)-sq(d)-eps;
    I margin=sq(1-bb)-sq(aa)-eps2;
    I tmax=((1+c)*aa+d*(1+bb)+eps1)/Z0;
    I Q=(sq(1+bb+tmax*d)+eps2+2*tmax*eps1+sq(tmax)*eps)/Z0;
    I gap=Q*sq(ratio/(1-ratio*tmax/lo));
    auto PR=[](const char*n,I x){printf("%s %.17g %.17g\n",n,double(x.l)/unit,double(x.h)/unit);};
    PR("lo",I(lo));PR("z0",z);PR("mu",mu);PR("ell",ell);PR("ar",ar);PR("raw",raw);PR("mean0",mean0);PR("mean1",mean1);
    PR("mass0",mass[0]);PR("mass1",mass[1]);PR("t2_0",t2[0]);PR("J",J);PR("V",V);PR("W0",W0);PR("C",C);PR("E",E);PR("A",A);PR("B",B);
    PR("err",err);PR("err2",err2);PR("diff",diff);PR("Z0",Z0);PR("margin",margin);PR("tmax",tmax);PR("Q",Q);PR("ratio",ratio);PR("gap",gap);
    return {margin.low(),gap.up(),err2,J,V,ratio};
}
void show(int i,bool second,Outcome o){
    printf("%d %d",i,second);
    for(I x:{o.margin,o.gap,o.err,o.J,o.V,o.nr}) printf(" %lld",(long long)x.h);
    puts("");
}
int main(int argc,char**argv){
    // args: alo ahi (integers in units 2^-48), second(0/1), lomin
    long long al=atoll(argv[1]),ah=atoll(argv[2]); int second=atoi(argv[3]); LOMIN=atoi(argv[4]);
    I delta=second?I(17)/20:I(-1)/4;
    I a(al,ah);
    auto o=verifyBox(a,delta,second,400);
    show(0,second,o);
}
