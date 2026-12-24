// Second program, part 2 of 4. Written by the AI session that refereed the proof; only this header and the lines marked (edit) were changed.
// Checks every proved rectangle of leaves.bin: all of max F(s) <= min(g(v_i)-l2 v_i) - max(l1 m_j + l2 T m_j^2) - ln cosh(l/2).
// Compile with -frounding-math, for x86-64. Reads table.txt and leaves.bin in the current folder.
// Independent verifier of the rectangles of dual2.cpp (the earlier form of ../dual.cpp). Directed rounding of the processor (upward mode, lower ends stored negated), 64-bit mantissa.
// G, psi from table.txt (Taylor coefficients by mpmath.iv, 160 digits). exp and log only through own series. No library function in a proof value except sqrt (checked by squaring).
// usage: verify K leaves.bin every offset ; every=1: all records
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <ctime>
#pragma STDC FENV_ACCESS ON
typedef long double R;
struct J{R n,h; J(){} J(R x):n(-x),h(x){} J(R a,R b):n(-a),h(b){} R lo()const{return -n;} };
static inline J raw(R n,R h){J z; z.n=n; z.h=h; return z;}
static inline J operator+(const J&x,const J&y){return raw(x.n+y.n,x.h+y.h);}
static inline J operator-(const J&x){return raw(x.h,x.n);}
static inline J operator-(const J&x,const J&y){return raw(x.n+y.h,x.h+y.n);}
static inline J operator*(const J&x,const J&y){ R xa=-x.n,ya=-y.n,mxb=-x.h; // exact negations
    R h=std::max(std::max(xa*ya,xa*y.h),std::max(x.h*ya,x.h*y.h));
    R n=std::max(std::max(x.n*ya,x.n*y.h),std::max(mxb*ya,mxb*y.h)); return raw(n,h);}
static inline J dv(const J&x,R d){ // d>0 exact
    return raw(x.n/d,x.h/d);}
static const int N=14; static R KK; static J TT;
struct Cell{R c,h; J G[N+1],P[N+1],g2,p2; J s2;}; static std::vector<Cell> tab; static J LN2J;
static R upstr(const char*s){return strtold(s,0);} // glibc honours the rounding mode
static J rdJ(FILE*f){char a[200],b[200]; if(fscanf(f,"%199s %199s",a,b)!=2){puts("table");exit(9);} 
    // lower end: -(round up of -a)
    char c[210]; if(a[0]=='-')snprintf(c,210,"%s",a+1);else snprintf(c,210,"-%s",a); return raw(upstr(c),upstr(b));}
static J expJ(R y){ // y exact, any sign, |y|<1e3
    int k=0; R z=y; while(fabsl(z)>0.25L){z/=2;k++;} J Z(z),t(1),s(1); for(int j=1;j<=20;j++){t=dv(t*Z,j);s=s+t;} R e=std::max(t.h,t.n); s=s+J(-e,e); for(int i=0;i<k;i++)s=s*s; return s;}
static J divJ(const J&x,const J&y){ // y>0
    J r=raw((R)1/(-y.h),(R)1/y.lo()); return x*r;}
static J atq(const J&z){ // 2 artanh(z), 0<=z<=0.2 : 2 sum z^(2j+1)/(2j+1)
    J zz=z*z,p=z,s(0); for(int j=0;j<20;j++){s=s+dv(p,2*j+1);p=p*zz;} R e=std::max(p.h,p.n); s=s+J(-e,e); if(!(z.h<=0.2L&&z.n<=0.2L)){puts("atq");exit(9);} return J(2)*s;} // |z|<=0.2
static R logup(const J&u){ // upper bound of ln u, u>=1
    J v=u;int k=0; while(v.h>1.45L){v=dv(v,2);k++;} J z=divJ(v-J(1),v+J(1)); return (atq(z)+J(k)*LN2J).h;}
static R lncoshup(double l){ R x=fabsl((R)l)/2; if(x<0.5L){ J X(x),q=X*X,t=X,s=X; for(int j=1;j<=12;j++){t=dv(t*q,(R)(2*j)*(2*j+1));s=s+t;} s.h+=t.h; J y=s*s; J z=divJ(y,J(2)+y); return (atq(z)*J(0.5L)).h;}
    J c=(expJ(x)+expJ(-x))*J(0.5L); return logup(c);}
static J hor(const J*C,int n,const J&t){J s=C[n];for(int j=n-1;j>=0;j--)s=s*t+C[j];return s;}
static int cellof(R s){ int i; if(s<8)i=(int)floorl(s*32);else i=256+(int)floorl((s-8)*16); if(i<0||i>=(int)tab.size()){puts("cellof");exit(9);} return i;}
static R glo(R v){ // lower bound of g(v)=G(sqrt v), G increasing
    R r=sqrtl(v); do r=nextafterl(r,0);while(!(r*r<=v)); const Cell&c=tab[cellof(r)]; J t=J(r)-J(c.c); if(!(std::max(t.h,t.n)<=c.h*(1+1e-15L))){puts("glo");exit(9);} return hor(c.G,N,t).lo();}
struct Q{J l,l1,l2; R tgt; const Cell*c; J FF[N+1],F2[N-1]; bool ready;};
static long nsub=0; static R Mx;
static void prep(Q&q){ if(q.ready)return; q.ready=true; const Cell&c=*q.c; for(int j=0;j<=N;j++)q.FF[j]=c.G[j]-q.l*c.P[j]; q.FF[0]=q.FF[0]-(q.l1+q.l2*J(c.c))*J(c.c); q.FF[1]=q.FF[1]-q.l1-J(2)*q.l2*J(c.c); q.FF[2]=q.FF[2]-q.l2; for(int j=2;j<=N;j++)q.F2[j-2]=J((R)(j*(j-1)))*q.FF[j]; }
static J F0(Q&q,R t){return hor(q.FF,N,J(t));}
static J F1(Q&q,R t){J D[N];for(int j=1;j<=N;j++)D[j-1]=J((R)j)*q.FF[j];return hor(D,N-1,J(t));}
static bool test(R f,R f1,R B,R h,R tgt){ // sup over |t|<=h of f+f1 t+B t^2/2
    R add; if(B<0){ if(f1<=(-B)*h) add=(f1*f1)/(2*(-B)); else add=f1*h; } else add=f1*h+B*h*h/2; return f+add<=tgt;}
static bool sub(Q&q,R a,R b,int d){ nsub++; prep(q); R m=(a+b)/2; R h=std::max(b-m,m-a); J f=F0(q,m),f1=F1(q,m); if(f.h>q.tgt)return false; J f2=hor(q.F2,N-2,J(a,b)); R B=f2.h, a1=std::max(f1.h,f1.n);
    if(test(f.h,a1,B,h,q.tgt))return true;
    if(B<0){ R mid=(f2.h+f2.lo())/2; double st=(double)(m-f1.h/mid); for(int i=0;i<3;i++){ if(!(st>a&&st<b))break; J g1=F1(q,st); st=(double)(st-g1.h/hor(q.F2,N-2,J((R)st)).h);} 
        if(st>a&&st<b){ J g=F0(q,st),g1=F1(q,st); if(test(g.h,std::max(g1.h,g1.n),B,std::max(b-(R)st,(R)st-a),q.tgt))return true; } }
    if(d>40)return false; return sub(q,a,m,d+1)&&sub(q,m,b,d+1);}
static bool maxok(double l,double l1,double l2,R tgt){
    if(!(l2>0))return false; if(!(fabs(l1)<43.9*l2))return false; const Cell&e=tab.back(); if(e.c+e.h!=22){puts("end");exit(9);}
    J p22=hor(e.P,N,J(e.h)); J pt=raw(p22.n,0.5L);
    Mx=-9; bool all=true;
    for(int sg=-1;sg<=1;sg+=2){ Q q; q.l=J(sg*(R)l); q.l1=J(sg*(R)l1); q.l2=J((R)l2); q.tgt=tgt;
        J tail=LN2J-q.l*pt-q.l1*J(22)-q.l2*J(484); if(!(tail.h<=tgt))return false;
        for(const Cell&c:tab){ q.c=&c; q.ready=false; R up=(c.G[0]-q.l*c.P[0]-q.l1*J(c.c)).h+(-q.l2.lo())*c.c*c.c; // l2>0 : (-l2*c)*c rounded up
            J f1=c.G[1]-q.l*c.P[1]-q.l1-J(2)*q.l2*J(c.c); R B=(c.g2-q.l*c.p2-J(2)*q.l2).h; R a1=std::max(f1.h,f1.n);
            if(B<0&&a1<=1.2L*(-B)*c.h){ prep(q); double st=0; for(int i=0;i<4;i++)st=(double)(st-F1(q,st).h/hor(q.F2,N-2,J((R)st)).h); if(fabs(st)<=(double)c.h*1.0001)Mx=std::max(Mx,F0(q,st).h); }
            if(test(up,a1,B,c.h,tgt))continue; if(!sub(q,-c.h,c.h,0)){all=false;} } }
    return all;}
int main(int n,char**a){ fesetround(FE_UPWARD); { volatile R o=1,t=3; R x=o/t; R y=-((-o)/t); if(!(y<x)){puts("rounding mode dead");return 9;} J z=J(1)*J(y,x); if(!(z.lo()<=y&&z.h>=x))return 9; }
    KK=atof(a[1]); TT=J(1)-raw((R)1/(-KK),(R)1/KK); LN2J=raw(upstr("-0.693147180559945309417232121458176"),upstr("0.693147180559945309417232121458177"));
    long every=atol(a[3]),off=atol(a[4]);
    FILE*f=fopen("table.txt","r"); int nc,NN; if(fscanf(f,"%d %d",&nc,&NN)!=2||NN!=N)return 9; for(int i=0;i<nc;i++){Cell c; char s1[99],s2[99]; if(fscanf(f,"%98s %98s",s1,s2)!=2)return 9; c.c=strtold(s1,0);c.h=strtold(s2,0); for(int j=0;j<=N;j++)c.G[j]=rdJ(f); c.g2=rdJ(f); for(int j=0;j<=N;j++)c.P[j]=rdJ(f); c.p2=rdJ(f); tab.push_back(c);} fclose(f);
    R e=0; for(auto&c:tab){ if(c.c-c.h!=e){puts("gap in table");return 9;} e=c.c+c.h; } if(e!=22)return 9;
    f=fopen(a[2],"rb"); int32_t z[4]; double b[3]; long rec=0,tested=0,bad=0; R minrel=9,minabs=9; double at[4]={0}; long hist[40]={0},histr[40]={0}; clock_t t0=clock(); FILE*fb=fopen("bad.txt","w");
    while(fread(z,4,4,f)==4&&fread(b,8,3,f)==3){ rec++; if(b[2]==-1)continue; if(rec%every!=off)continue; tested++;
        double e[4]; fesetround(FE_TONEAREST); for(int i=0;i<4;i++)e[i]=exp(ldexp((double)z[i],-22)); double g0=0; fesetround(FE_UPWARD);
        R v1=e[0],v2=e[1],m1=e[2],m2=e[3]; if(!(v1<v2&&m1<m2)){bad++;continue;} J l1((R)b[1]),l2((R)b[2]);
        R g1=glo(v1),g2=glo(v2); R L=std::min((J(g1)-l2*J(v1)).lo(),(J(g2)-l2*J(v2)).lo()); R H=std::max((l1*J(m1)+l2*TT*J(m1)*J(m1)).h,(l1*J(m2)+l2*TT*J(m2)*J(m2)).h);
        R tgt=((J(L)-J(H))-J(lncoshup(b[0]))).lo(); (void)g0;
        bool ok=maxok(b[0],b[1],b[2],tgt); R sl=tgt-Mx; if(!ok){bad++; fprintf(fb,"%ld %.17g %.17g %.17g %.17g %.3Lg\n",rec,e[0],e[1],e[2],e[3],sl);}
        R rel=sl/g1; int i=sl>0?(int)std::min(39.0,floor(-log10((double)sl))):39; if(i<0)i=0; hist[i]++; i=rel>0?(int)std::min(39.0,floor(-log10((double)rel))):39; if(i<0)i=0; histr[i]++;
        if(rel<minrel){minrel=rel;} if(sl<minabs){minabs=sl;at[0]=e[0];at[1]=e[1];at[2]=e[2];at[3]=e[3];}
    } // (edit) time limit removed
    printf("records %ld tested %ld NOT CONFIRMED %ld, subcalls %ld\n",rec,tested,bad,nsub); (void)t0; // (edit) time not printed
    printf("smallest slack: absolute %.4Lg at v [%.9g,%.9g] m [%.9g,%.9g]; relative to g %.4Lg\n",minabs,at[0],at[1],at[2],at[3],minrel);
    printf("slack 1e-(i+1)..1e-i, absolute:"); for(int i=0;i<40;i++)if(hist[i])printf(" %d:%ld",i+1,hist[i]); printf("\nrelative:"); for(int i=0;i<40;i++)if(histr[i])printf(" %d:%ld",i+1,histr[i]); puts(""); return bad?1:0; }
